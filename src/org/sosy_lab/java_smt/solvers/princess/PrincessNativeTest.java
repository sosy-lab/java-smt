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

import com.google.common.collect.ImmutableList;
import org.junit.Test;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.NumeralFormula.IntegerFormula;
import org.sosy_lab.java_smt.api.SolverException;
import org.sosy_lab.java_smt.test.SolverBasedTest0;

/**
 * Princess-specific tests.
 *
 * <p>Quantification over Boolean variables is not supported by our Princess backend yet, see
 * https://github.com/sosy-lab/java-smt/issues/472. Princess itself supports it, as its SMT-LIB
 * parser binds Boolean variables as terms of sort MultipleValueBool.
 */
public class PrincessNativeTest extends SolverBasedTest0 {

  @Override
  protected Solvers solverToUse() {
    return Solvers.PRINCESS;
  }

  @Test
  public void eliminateExistentiallyQuantifiedBooleanVariable()
      throws SolverException, InterruptedException {
    BooleanFormula b = bmgr.makeVariable("b");
    IntegerFormula x = imgr.makeVariable("x");
    BooleanFormula xIsPositive = imgr.greaterThan(x, imgr.makeNumber(0));

    // exists b. (b & x > 0)  <=>  x > 0
    BooleanFormula quantified = qmgr.exists(ImmutableList.of(b), bmgr.and(b, xIsPositive));

    assertThatFormula(qmgr.eliminateQuantifiers(quantified)).isEquivalentTo(xIsPositive);
  }

  @Test
  public void solveUniversallyQuantifiedBooleanVariable()
      throws SolverException, InterruptedException {
    BooleanFormula b = bmgr.makeVariable("b");
    IntegerFormula x = imgr.makeVariable("x");
    BooleanFormula xIsPositive = imgr.greaterThan(x, imgr.makeNumber(0));

    // forall b. (b | x > 0)  <=>  x > 0
    BooleanFormula quantified = qmgr.forall(ImmutableList.of(b), bmgr.or(b, xIsPositive));

    assertThatFormula(bmgr.and(quantified, xIsPositive)).isSatisfiable();
    assertThatFormula(bmgr.and(quantified, bmgr.not(xIsPositive))).isUnsatisfiable();
  }
}
