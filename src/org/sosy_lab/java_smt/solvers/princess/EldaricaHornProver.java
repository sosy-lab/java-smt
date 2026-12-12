/*
 * This file is part of JavaSMT,
 * an API wrapper for a collection of SMT solvers:
 * https://github.com/sosy-lab/java-smt
 *
 * SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>
 *
 * SPDX-License-Identifier: Apache-2.0
 */

package org.sosy_lab.java_smt.solvers.princess;

import ap.api.SimpleAPI;
import ap.parser.IAtom;
import ap.parser.IFormula;
import ap.terfor.preds.Predicate;
import com.google.common.base.Preconditions;
import java.io.OutputStream;
import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Optional;
import java.util.Set;
import lazabs.GlobalParameters;
import lazabs.horn.CEGARHornWrapper;
import lazabs.horn.Util.Dag;
import lazabs.horn.Util.NullStream$;
import lazabs.horn.abstractions.EmptyVerificationHints$;
import lazabs.horn.bottomup.HornClauses.Clause;
import lazabs.horn.preprocessor.DefaultPreprocessor;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.HornProverEnvironment;
import org.sosy_lab.java_smt.api.Model;
import org.sosy_lab.java_smt.api.SolverContext.ProverOptions;
import org.sosy_lab.java_smt.api.SolverException;
import org.sosy_lab.java_smt.solvers.princess.eldarica.PrincessHornClausifier;
import scala.Console$;
import scala.Function0;
import scala.collection.JavaConverters;
import scala.collection.immutable.Map;
import scala.jdk.javaapi.CollectionConverters;
import scala.util.Either;

public class EldaricaHornProver extends PrincessAbstractProver<Void>
    implements HornProverEnvironment {
  private final List<Clause> clauses = new ArrayList<>();
  private final PrincessHornClausifier clausifier = new PrincessHornClausifier();

  @Nullable
  private Either<Function0<Map<Predicate, IFormula>>, Function0<Dag<IAtom>>> result = null;

  private static final boolean DEBUG_LOGGING = "true".equals(System.getenv("ELDARICA_DEBUG"));

  static {
    if (DEBUG_LOGGING) {
      GlobalParameters.get().setLogLevel(3);
      GlobalParameters.get().log_$eq(true);
    } else {
      GlobalParameters.get().setLogLevel(0);
      GlobalParameters.get().log_$eq(false);
    }
  }

  public EldaricaHornProver(
      PrincessFormulaManager pMgr,
      PrincessFormulaCreator creator,
      SimpleAPI pApi,
      ShutdownNotifier pShutdownNotifier,
      Set<ProverOptions> pOptions) {
    super(pMgr, creator, pApi, pShutdownNotifier, pOptions);
  }

  @Override
  @Nullable
  protected Void addConstraintImpl(BooleanFormula constraint) {
    Preconditions.checkState(!closed);

    final IFormula formula = (IFormula) mgr.extractInfo(constraint);

    this.clauses.addAll(clausifier.toClauses(formula));

    return null;
  }

  /**
   * Passes all clauses to Eldarica and solves them.
   *
   * @return Either (left) a model if sat, otherwise (right) a counter example.
   */
  private Either<Function0<Map<Predicate, IFormula>>, Function0<Dag<IAtom>>> solve() {
    if (this.result != null) {
      return this.result;
    }
    OutputStream stream = DEBUG_LOGGING ? System.err : NullStream$.MODULE$;

    // Eldarica prints to the error stream of Scala, redirect it while solving.
    this.result =
        Console$.MODULE$.withErr(
            stream,
            () -> {
              var scalaClauses = CollectionConverters.asScala(this.clauses).toSeq();
              var preprocessor = new DefaultPreprocessor();
              var preprocessed =
                  preprocessor.process(scalaClauses, EmptyVerificationHints$.MODULE$);

              var wrapper =
                  new CEGARHornWrapper(
                      scalaClauses,
                      preprocessed._1(),
                      preprocessed._2(),
                      preprocessed._3(),
                      false,
                      stream);
              return wrapper.result();
            });
    return this.result;
  }

  @Override
  protected boolean isUnsatImpl() throws SolverException {
    return solve().isRight();
  }

  @Override
  protected void setChanged() {
    result = null;
  }

  @Override
  public Model getModelImpl() throws SolverException {
    var solution = solve();
    Preconditions.checkState(
        solution.isLeft(), "A model is only available if the Horn clauses are satisfiable.");
    Map<Predicate, IFormula> model = solution.left().toOption().get().apply();

    return new EldaricaModel(JavaConverters.asJava(model), this, creator);
  }

  @Override
  public List<BooleanFormula> getUnsatCore() {
    throw new UnsupportedOperationException();
  }

  @Override
  public Optional<List<BooleanFormula>> unsatCoreOverAssumptions(
      Collection<BooleanFormula> assumptions) {
    throw new UnsupportedOperationException();
  }

  @Override
  public boolean isUnsatWithAssumptions(Collection<BooleanFormula> assumptions)
      throws SolverException, InterruptedException {
    throw new UnsupportedOperationException();
  }

  @Override
  protected boolean hasPersistentModel() {
    return false;
  }

  @Override
  public @Nullable Void push(BooleanFormula f) throws InterruptedException {
    throw new UnsupportedOperationException();
  }

  @Override
  protected void popImpl() {
    throw new UnsupportedOperationException();
  }

  @Override
  protected PrincessModel getEvaluatorWithoutChecks() throws SolverException {
    throw new UnsupportedOperationException();
  }
}
