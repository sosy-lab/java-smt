/*
 * This file is part of JavaSMT,
 * an API wrapper for a collection of SMT solvers:
 * https://github.com/sosy-lab/java-smt
 *
 * SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>
 *
 * SPDX-License-Identifier: Apache-2.0
 */

package org.sosy_lab.java_smt.solvers.yices2;

import static org.sosy_lab.common.collect.Collections3.transformedImmutableSetCopy;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import com.google.common.collect.Sets;
import com.google.common.primitives.Ints;
import com.sri.yices.Config;
import com.sri.yices.Context;
import com.sri.yices.InterpolationContext;
import com.sri.yices.Status;
import com.sri.yices.Terms;
import com.sri.yices.YicesException;
import java.util.Collection;
import java.util.List;
import java.util.Set;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.BooleanFormulaManager;
import org.sosy_lab.java_smt.api.InterpolatingProverEnvironment;
import org.sosy_lab.java_smt.api.SolverContext.ProverOptions;
import org.sosy_lab.java_smt.api.SolverException;
import org.sosy_lab.java_smt.basicimpl.ShutdownHook;
import org.sosy_lab.java_smt.solvers.yices2.Yices2SolverContext.Yices2Parameters;

class Yices2InterpolatingProver extends Yices2AbstractProver<Integer>
    implements InterpolatingProverEnvironment<Integer> {

  private static final ImmutableSet<String> ACCEPTED_INTERPOLATION_ERROR_MESSAGES =
      ImmutableSet.of(
          "mcsat: unsupported theory\n",
          "mcsat: assumption variable has a type that mcsat cannot decide on\n");

  Yices2InterpolatingProver(
      Yices2FormulaCreator creator,
      Set<ProverOptions> pOptions,
      BooleanFormulaManager pBmgr,
      ShutdownNotifier pShutdownNotifier,
      Yices2Parameters pSolverParameters) {
    super(creator, pOptions, pBmgr, pShutdownNotifier, pSolverParameters);
  }

  @Override
  protected @Nullable Integer addConstraintImpl(BooleanFormula constraint)
      throws InterruptedException {
    return addConstraint0(constraint);
  }

  Context newInterpolationContext() {
    try (var cfg = new Config()) {
      cfg.set("solver-type", "mcsat");
      cfg.set("mode", "interactive");
      cfg.set("model-interpolation", "true");
      return new Context(cfg);
    }
  }

  @Override
  public BooleanFormula getInterpolant(Collection<Integer> formulasOfA)
      throws SolverException, InterruptedException {
    var setA = ImmutableSet.copyOf(formulasOfA);
    var setB = Sets.difference(getAssertedConstraintIds(), setA);

    try (var ctxA = newInterpolationContext();
        var ctxB = newContext()) {

      ctxA.assertFormulas(Ints.toArray(transformedImmutableSetCopy(setA, stack.peekLast()::get)));
      ctxB.assertFormulas(Ints.toArray(transformedImmutableSetCopy(setB, stack.peekLast()::get)));

      if (ctxB.getStatus() == Status.UNSAT) {
        return creator.encapsulateBoolean(Terms.mkTrue());
      } else {
        return creator.encapsulateBoolean(interpolate(ctxA, ctxB));
      }
    }
  }

  @SuppressWarnings("try") // ShutdownHook is never referenced, and this is correct.
  private int interpolate(Context ctxA, Context ctxB) throws InterruptedException, SolverException {
    var context = new InterpolationContext(ctxA, ctxB);

    Status status;
    try (ShutdownHook hook =
        new ShutdownHook(
            shutdownNotifier,
            () -> {
              ctxA.stopSearch();
              ctxB.stopSearch();
            })) {
      shutdownNotifier.shutdownIfNecessary();
      try {
        status = context.check(null, false);
      } catch (YicesException e) {
        if (ACCEPTED_INTERPOLATION_ERROR_MESSAGES.contains(e.getMessage())) {
          throw new SolverException(e.getMessage().stripTrailing());
        } else {
          throw e;
        }
      }
    }

    switch (status) {
      case INTERRUPTED -> throw new InterruptedException();
      case UNSAT -> {
        return context.getInterpolant();
      }
      case SAT -> throw new RuntimeException("Inconsistent SAT result during interpolation");
      case UNKNOWN ->
          throw new SolverException(
              "Solver returned 'Unknown' while trying to interpolate. It's possible that the"
                  + " formulas use a theory that is not supported by the MCSat solver.");
      default ->
          throw new AssertionError(
              String.format(
                  "Invalid solver status %s while interpolating. Please report this bug to the"
                      + " JavaSMT developers",
                  status));
    }
  }

  @Override
  public List<BooleanFormula> getSeqInterpolants(List<? extends Collection<Integer>> partitions)
      throws SolverException, InterruptedException {

    var groups =
        partitions.stream()
            .map(partition -> partition.stream().map(stack.peekLast()::get).toList())
            .toList();

    try (var ctxA = newInterpolationContext();
        var ctxB = newContext()) {

      // Start by pushing A2..A(k) onto the B stack
      // B = A2
      //     ...
      //     Ak-1
      //     Ak
      // Since we can only push formulas while the stack is not unsatisfiable, some of the initial
      // groups may be missing. We can skip these initial groups and simply return 'true' as
      // interpolants until B is no longer unsat by itself
      int skipped = 0;
      for (int i = groups.size() - 1; i > 0; i--) {
        ctxB.push();
        ctxB.assertFormulas(groups.get(i));
        if (ctxB.getStatus() == Status.UNSAT) {
          ctxB.pop();
          skipped = i;
          break;
        }
      }
      ImmutableList.Builder<BooleanFormula> builder = ImmutableList.builder();

      // I(0) = true
      var lastItp = Terms.mkTrue();

      // Calculate an inductive interpolation sequence
      for (int i = 0; i < groups.size() - 1; i++) {
        if (i < skipped) {
          // Skip the initial part of the sequence where B was 'false'
          builder.add(creator.encapsulateBoolean(lastItp));

        } else {
          ctxA.push();

          ctxA.assertFormula(lastItp);
          ctxA.assertFormulas(groups.get(i));

          // Calculate the next interpolant in the sequence
          // A: I(i-1) & A(i)
          // B: A(i+1) & A(i+2) & ... & A(k)
          lastItp = interpolate(ctxA, ctxB);
          builder.add(creator.encapsulateBoolean(lastItp));

          ctxA.pop(); // Reset A
          ctxB.pop(); // Remove A(i+1) from B
        }
      }

      return builder.build();
    }
  }

  @Override
  public List<BooleanFormula> getTreeInterpolants(
      List<? extends Collection<Integer>> partitionedFormulas, int[] startOfSubTree)
      throws SolverException, InterruptedException {
    throw new UnsupportedOperationException();
  }
}
