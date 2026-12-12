/*
 * This file is part of JavaSMT,
 * an API wrapper for a collection of SMT solvers:
 * https://github.com/sosy-lab/java-smt
 *
 * SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>
 *
 * SPDX-License-Identifier: Apache-2.0
 */

package org.sosy_lab.java_smt.test.horn;

import static com.google.common.truth.Truth.assertThat;
import static com.google.common.truth.TruthJUnit.assume;
import static org.junit.Assert.assertThrows;

import com.google.common.io.Resources;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import org.junit.Test;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.FormulaType;
import org.sosy_lab.java_smt.api.HornProverEnvironment;
import org.sosy_lab.java_smt.api.SolverContext;
import org.sosy_lab.java_smt.api.SolverContext.ProverOptions;
import org.sosy_lab.java_smt.test.SolverBasedTest0;

/**
 * Tests for {@link HornProverEnvironment}. Most tests only check the result of {@link
 * HornProverEnvironment#isUnsat()} for a fixed set of Horn clauses.
 */
// TODO Missing tests:
//  - push and pop, including constraints that are removed with pop
//  - adding constraints after a result was computed, and repeated calls of isUnsat
//  - shutdown requests before and during isUnsat
//  - close, and the usage of a prover after close
//  - unsat cores and assumptions (currently UnsupportedOperationException)
//  - models: evaluation of formulas, and a check of the model that does not depend on the
//    textual representation of the solution of Eldarica
//  - the delegates for logging, statistics, synchronization, tracing, and debugging
//  - Horn clauses that are created via the API and use quantifiers
public class HornProverEnvironmentTest extends SolverBasedTest0.ParameterizedSolverBasedTest0 {

  @Test
  public void hornJavaSMT() throws Exception {
    requireHorn();
    var intf = context.getFormulaManager().getIntegerFormulaManager();
    var horn = context.getFormulaManager().getBooleanFormulaManager();

    var varA = horn.makeVariable("a");
    var varB = horn.makeVariable("b");
    var varC = horn.makeVariable("c");

    var varE = intf.makeVariable("e");
    var n1 = intf.makeNumber(1);

    var clause1 = horn.implication(horn.and(intf.greaterOrEquals(varE, n1), varB, varC), varA);
    var clause2 = horn.not(varB); // query without head
    var clause3 = horn.implication(varC, varA);
    {
      var prover = context.newProverEnvironment();

      prover.addConstraint(clause1);
      prover.addConstraint(clause2);
      prover.addConstraint(clause3);

      assertThat(prover.isUnsat()).isFalse();
    }
    {
      var prover = context.newHornProverEnvironment();

      prover.addConstraint(clause1);
      prover.addConstraint(clause2);
      prover.addConstraint(clause3);

      assertThat(prover.isUnsat()).isFalse();
    }
  }

  @Test
  public void hornJavaSMTPredicate() throws Exception {
    requireHorn();
    // Pretty much taken from
    // https://github.com/uuverifiers/eldarica/blob/master/src/test/scala/lazabs/horn/HornAPI.scala#L55
    var integer = context.getFormulaManager().getIntegerFormulaManager();
    var horn = context.getFormulaManager().getBooleanFormulaManager();
    var uf = context.getFormulaManager().getUFManager();

    var p0 = uf.declareUF("p0", FormulaType.BooleanType, FormulaType.IntegerType);
    var p1 = uf.declareUF("p1", FormulaType.BooleanType, FormulaType.IntegerType);
    var p2 = uf.declareUF("p2", FormulaType.BooleanType, FormulaType.IntegerType);

    var n0 = integer.makeNumber(0);
    var n1 = integer.makeNumber(1);
    var n2 = integer.makeNumber(2);

    var x = integer.makeVariable("x");

    var p0X = uf.callUF(p0, jList(x));
    var p0XMinus1 = uf.callUF(p0, jList(integer.subtract(x, n1)));
    var p1X = uf.callUF(p1, jList(x));
    var p2X = uf.callUF(p2, jList(x));

    var clause1 = horn.implication(integer.greaterThan(x, n2), p0X);
    var clause2 = horn.implication(horn.and(p0X, integer.greaterThan(x, n0)), p1X);
    var clause3 = horn.implication(p1X, p0XMinus1);
    var clause4 = horn.implication(horn.and(p0X, integer.lessOrEquals(x, n0)), p2X);
    // query without head
    var clause5 = horn.not(horn.and(p2X, integer.greaterOrEquals(x, n0)));
    {
      var prover = context.newProverEnvironment();

      prover.addConstraint(clause1);
      prover.addConstraint(clause2);
      prover.addConstraint(clause3);
      prover.addConstraint(clause4);
      prover.addConstraint(clause5);

      assertThat(prover.isUnsat()).isFalse();
    }
    {
      var prover = context.newHornProverEnvironment();

      prover.addConstraint(clause1);
      prover.addConstraint(clause2);
      prover.addConstraint(clause3);
      prover.addConstraint(clause4);
      prover.addConstraint(clause5);

      // p0(3), p1(3), p0(2), p1(2), p0(1), p1(1), p0(0), p2(0) are derivable, the query fails.
      assertThat(prover.isUnsat()).isTrue();
    }
  }

  private HornProverEnvironment solveSmtLib2(
      final String file, SolverContext.ProverOptions... options) throws Exception {
    requireHorn();
    var input =
        Resources.toString(
            Resources.getResource(HornProverEnvironmentTest.class, file + ".smt2"),
            StandardCharsets.UTF_8);

    var formula = context.getFormulaManager();
    var constraints = formula.parseAll(input);

    var prover = context.newHornProverEnvironment(options);

    for (var constraint : constraints) {
      prover.addConstraint(constraint);
    }

    return prover;
  }

  @Test
  public void smt_02_c_000() throws Exception {
    var prover = solveSmtLib2("02.c_000");

    assertThat(prover.isUnsat()).isFalse();
  }

  @Test
  public void smt_01_c_bv_000() throws Exception {
    var prover = solveSmtLib2("01.c-bv_000");

    assertThat(prover.isUnsat()).isFalse();
  }

  @Test
  public void smt_ch_triangle_location_nr_2_bv_000() throws Exception {
    var prover = solveSmtLib2("ch-triangle-location-nr.2-bv_000");

    assertThat(prover.isUnsat()).isTrue();
  }

  @Test
  public void smt_prusti_3_pass_paper_Examples_points_compress_000() throws Exception {
    var prover = solveSmtLib2("prusti-3-pass-paper_examples-points-compress_000");

    assertThat(prover.isUnsat()).isFalse();
  }

  @Test
  public void smt_38_c_000() throws Exception {
    var prover = solveSmtLib2("38.c_000");

    assertThat(prover.isUnsat()).isFalse();
  }

  // test for ex quantifier inside formula
  @Test
  public void smt_s_split_09_000() throws Exception {
    // TODO Eldarica (also when executed directly) does not terminate within several minutes.
    //  Find options for Eldarica that solve this task, or replace the task.
    assume()
        .withMessage("Eldarica does not solve this task within reasonable time")
        .that(solver)
        .isNotEqualTo(Solvers.PRINCESS);
    var prover = solveSmtLib2("s_split_09_000");

    assertThat(prover.isUnsat()).isTrue();
  }

  // test for rewriting equation ITE terms and epsilon terms
  @Test
  public void smt_s_split_18_000() throws Exception {
    var prover = solveSmtLib2("s_split_18_000");

    assertThat(prover.isUnsat()).isFalse();
  }

  // test for rewriting deep nested ITE terms
  @Test
  public void smt_rewrite_ite() throws Exception {
    var prover = solveSmtLib2("rewrite_ite");

    assertThat(prover.isUnsat()).isFalse();
  }

  @Test
  public void smt_two_counters_e3_325_000() throws Exception {
    var prover = solveSmtLib2("two_counters_e3_325_000");

    assertThat(prover.isUnsat()).isTrue();
  }

  @Test
  public void smt_O0_fibo_10_false_unreach_call_000() throws Exception {
    var prover = solveSmtLib2("O0_fibo_10_false-unreach-call_000");

    assertThat(prover.isUnsat()).isTrue();
  }

  @Test
  public void smt_O0_count_up_down_false_unreach_call_true_termination_000() throws Exception {
    var prover = solveSmtLib2("O0_count_up_down_false-unreach-call_true-termination_000");

    assertThat(prover.isUnsat()).isTrue();
  }

  @Test
  public void smt_shift_right_negative_lvalue_int16_sol_2_000() throws Exception {
    var prover = solveSmtLib2("shift_right_negative_lvalue_int16.sol_2_000");

    assertThat(prover.isUnsat()).isTrue();
  }

  @Test
  public void smt_s_split_37_000() throws Exception {
    var prover = solveSmtLib2("s_split_37_000");

    assertThat(prover.isUnsat()).isTrue();
  }

  @Test
  public void smt_s_split_23_000() throws Exception { // endless looking for interpolants
    var prover = solveSmtLib2("s_split_23_000");

    assertThat(prover.isUnsat()).isFalse();
  }

  @Test
  public void smt_small_unsat() throws Exception {
    /*
    mc(A,B) :- ((A + -100) >= 1),(B = (A + -10)).
    mc(A,B) :- (A =< 100),mc(C,B),(D = (A + 11)),mc(D,C).
    false :- \+((A = 91)),(B =< 101),mc(B,A).
     */

    var prover = solveSmtLib2("small_unsat");

    assertThat(prover.isUnsat()).isTrue();
  }

  @Test
  public void smt_small_sat() throws Exception {
    /*
    mc(A,B) :- ((A + -100) >= 1),(B = (A + -10)).
    mc(A,B) :- (A =< 100),mc(C,B),(D = (A + 11)),mc(D,C).
    false :- \+((A = 91)),(B =< 101),mc(B,A).
     */

    var prover = solveSmtLib2("small_sat");

    assertThat(prover.isUnsat()).isFalse();
  }

  @Test
  public void smt_small_unsat_model() throws Exception {
    var prover = solveSmtLib2("small_unsat", ProverOptions.GENERATE_MODELS);

    assertThat(prover.isUnsat()).isTrue();
    assertThrows(Exception.class, () -> prover.getModel());
  }

  @Test
  public void smt_small_sat_model() throws Exception {
    var prover = solveSmtLib2("small_sat", ProverOptions.GENERATE_MODELS);

    assertThat(prover.isUnsat()).isFalse();
    var model = prover.getModel().asList();

    assertThat(model).hasSize(1);

    var fun = model.iterator().next();

    assertThat(fun.getName()).isEqualTo("fun");
    assertThat(fun.getAssignmentAsFormula().toString()).contains("-91 + _1");
    var value = (Object[]) fun.getValue();
    assertThat(value).hasLength(2);
    assertThat(value[0]).isNull(); // does not matter
    assertThat(value[1]).isEqualTo(BigInteger.valueOf(91));
  }

  private HornProverEnvironment proverFor(String smtLib2) throws Exception {
    requireHorn();
    var prover = context.newHornProverEnvironment();
    for (var constraint : context.getFormulaManager().parseAll(smtLib2)) {
      prover.addConstraint(constraint);
    }
    return prover;
  }

  @Test
  public void booleanVariablesAsPredicates() throws Exception {
    var prover =
        proverFor(
            "(declare-fun p () Bool)(declare-fun q () Bool)"
                + "(assert (=> q p))"
                + "(assert (=> p false))");

    assertThat(prover.isUnsat()).isFalse();
  }

  @Test
  public void severalClausesInOneConstraint() throws Exception {
    var prover =
        proverFor(
            "(declare-fun P (Int) Bool)(declare-fun Q (Int) Bool)"
                + "(assert (and (P 1)"
                + "  (forall ((x Int)) (=> (P x) (Q x)))"
                + "  (forall ((x Int)) (or (not (P x)) (not (Q x))))))");

    assertThat(prover.isUnsat()).isTrue();
  }

  @Test
  public void disjunctionInBody() throws Exception {
    var prover =
        proverFor(
            "(declare-fun P (Int) Bool)(declare-fun Q (Int) Bool)(declare-fun R (Int) Bool)"
                + "(assert (Q 1))"
                + "(assert (forall ((x Int)) (=> (or (P x) (Q x)) (R x))))"
                + "(assert (forall ((x Int)) (=> (R x) false)))");

    assertThat(prover.isUnsat()).isTrue();
  }

  @Test
  public void nonHornClauseIsRejected() {
    requireHorn(); // outside of assertThrows, such that other solvers are skipped
    assertThrows(
        IllegalArgumentException.class,
        () ->
            proverFor(
                "(declare-fun P (Int) Bool)(declare-fun Q (Int) Bool)"
                    + "(assert (forall ((x Int)) (or (P x) (Q x))))"));
  }

  @SuppressWarnings("varargs")
  @SafeVarargs
  private <A> java.util.List<A> jList(A... vars) {
    return java.util.Arrays.asList(vars);
  }
}
