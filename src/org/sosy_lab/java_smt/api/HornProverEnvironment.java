// This file is part of JavaSMT,
// an API wrapper for a collection of SMT solvers:
// https://github.com/sosy-lab/java-smt
//
// SPDX-FileCopyrightText: 2020 Dirk Beyer <https://www.sosy-lab.org>
//
// SPDX-License-Identifier: Apache-2.0

package org.sosy_lab.java_smt.api;

import org.checkerframework.checker.nullness.qual.Nullable;

/**
 * A prover for constrained Horn clauses.
 *
 * <p>Horn constraints usually need to be a closed formula of the form {@code forall x1, ..., xn.
 * (body -> head)}, as in SMT-LIB2 with the logic {@code HORN}, {@code body -> head}, should
 * there be no bound variables. Solvers usually allow additional constraints not following
 * these forms though.
 *
 * <p>Unsat-cores and solving with assumptions are not supported and throw an {@link
 * UnsupportedOperationException}.
 */
public interface HornProverEnvironment extends BasicProverEnvironment<Void>, AutoCloseable {

  /**
   * Push a backtracking point and add a Horn clause to the current stack.
   *
   * @throws IllegalArgumentException if the formula is not a Horn clause
   */
  @Override
  @Nullable
  default Void push(BooleanFormula f) throws InterruptedException {
    return BasicProverEnvironment.super.push(f);
  }

  /**
   * Add a Horn clause to the latest backtracking point.
   *
   * @throws IllegalArgumentException if the formula is not a Horn clause
   */
  @Override
  @Nullable Void addConstraint(BooleanFormula constraint) throws InterruptedException;
}
