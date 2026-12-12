// This file is part of JavaSMT,
// an API wrapper for a collection of SMT solvers:
// https://github.com/sosy-lab/java-smt
//
// SPDX-FileCopyrightText: 2020 Dirk Beyer <https://www.sosy-lab.org>
//
// SPDX-License-Identifier: Apache-2.0

package org.sosy_lab.java_smt.test;

import static com.google.common.truth.Truth.assertThat;
import static com.google.common.truth.Truth.assertWithMessage;
import static com.google.common.truth.Truth.assert_;
import static com.google.common.truth.TruthJUnit.assume;
import static org.junit.Assert.assertThrows;
import static org.sosy_lab.java_smt.api.FormulaType.IntegerType;
import static org.sosy_lab.java_smt.api.FormulaType.getBitvectorTypeWithSize;
import static org.sosy_lab.java_smt.test.ProverEnvironmentSubject.assertThat;

import com.google.common.collect.FluentIterable;
import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.Iterables;
import com.google.common.collect.Maps;
import com.google.common.collect.Range;
import com.google.errorprone.annotations.CanIgnoreReturnValue;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.function.Function;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.junit.Before;
import org.junit.Test;
import org.sosy_lab.common.rationals.Rational;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.ArrayFormula;
import org.sosy_lab.java_smt.api.BasicProverEnvironment;
import org.sosy_lab.java_smt.api.BitvectorFormula;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.FloatingPointFormula;
import org.sosy_lab.java_smt.api.FloatingPointNumber;
import org.sosy_lab.java_smt.api.Formula;
import org.sosy_lab.java_smt.api.FormulaType;
import org.sosy_lab.java_smt.api.FormulaType.ArrayFormulaType;
import org.sosy_lab.java_smt.api.FormulaType.BitvectorType;
import org.sosy_lab.java_smt.api.FunctionDeclaration;
import org.sosy_lab.java_smt.api.FunctionDeclarationKind;
import org.sosy_lab.java_smt.api.Model;
import org.sosy_lab.java_smt.api.Model.ValueAssignment;
import org.sosy_lab.java_smt.api.NumeralFormula.IntegerFormula;
import org.sosy_lab.java_smt.api.NumeralFormula.RationalFormula;
import org.sosy_lab.java_smt.api.ProverEnvironment;
import org.sosy_lab.java_smt.api.SolverContext.ProverOptions;
import org.sosy_lab.java_smt.api.SolverException;
import org.sosy_lab.java_smt.api.visitors.DefaultFormulaVisitor;

/** Test that values from models are appropriately parsed. */
public class ModelTest extends SolverBasedTest0.ParameterizedSolverBasedTest0 {

  // A list of variables to test that model variable names are correctly applied
  private static final ImmutableList<String> VARIABLE_NAMES =
      ImmutableList.of(
          "x",
          "x-x",
          "x::x",
          "@x",
          "x@",
          "x@x",
          "@x@",
          "BTOR_1@",
          "BTOR_1@var",
          "BTOR",
          "BTOR_",
          "BTOR_@",
          "BTOR_1",
          "\"x",
          "x\"",
          "\"xx\"",
          "\"x\"\"x\"",
          "x ",
          " x",
          " x ");

  private static final ArrayFormulaType<IntegerFormula, IntegerFormula> ARRAY_TYPE_INT_INT =
      FormulaType.getArrayType(IntegerType, IntegerType);
  private static final ArrayFormulaType<BitvectorFormula, BitvectorFormula> ARRAY_TYPE_BV32_BV32 =
      FormulaType.getArrayType(getBitvectorTypeWithSize(32), getBitvectorTypeWithSize(32));

  private static final ImmutableList<Solvers> SOLVERS_WITH_PARTIAL_MODEL =
      ImmutableList.of(Solvers.Z3, Solvers.Z3_WITH_INTERPOLATION, Solvers.PRINCESS);
  private static final ImmutableList<Solvers> SOLVERS_WITH_PERSISTENT_MODEL =
      ImmutableList.of(
          Solvers.MATHSAT5,
          Solvers.Z3,
          Solvers.Z3_WITH_INTERPOLATION,
          Solvers.SMTINTERPOL,
          Solvers.YICES2);

  /** Model value for irrelevant variable. */
  private BigInteger defaultValue;

  @Before
  public void setup() {
    requireModel();

    defaultValue =
        switch (solverToUse()) {
          case SMTINTERPOL, Z3 -> BigInteger.TWO;
          case BOOLECTOR -> BigInteger.valueOf(255);
          default -> BigInteger.ZERO;
        };
  }

  @Test
  public void testEmpty() throws SolverException, InterruptedException {
    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        assertThat(m).isEmpty();
      }

      assertThat(prover.getModelAssignments()).isEmpty();
    }
  }

  @Test
  public void testModelAccessWithoutSatCheck() throws InterruptedException {
    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      assertThrows(IllegalStateException.class, prover::getModel);
      prover.push(bmgr.makeTrue());
      assertThrows(IllegalStateException.class, prover::getModel);
      prover.push(bmgr.makeVariable("x"));
      assertThrows(IllegalStateException.class, prover::getModel);
    }
  }

  @Test
  public void testOnlyTrue() throws SolverException, InterruptedException {
    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(bmgr.makeTrue());
      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        assertThat(m).isEmpty();
      }

      assertThat(prover.getModelAssignments()).isEmpty();
    }
  }

  @Test
  public void testGetSmallIntegers() throws SolverException, InterruptedException {
    requireIntegers();
    testModelGetters(
        imgr.equal(imgr.makeVariable("x"), imgr.makeNumber(10)),
        imgr.makeVariable("x"),
        BigInteger.valueOf(10),
        "x");
  }

  @Test
  public void testGetNegativeIntegers() throws SolverException, InterruptedException {
    requireIntegers();
    testModelGetters(
        imgr.equal(imgr.makeVariable("x"), imgr.makeNumber(-10)),
        imgr.makeVariable("x"),
        BigInteger.valueOf(-10),
        "x");
  }

  @Test
  public void testGetLargeIntegers() throws SolverException, InterruptedException {
    requireIntegers();
    BigInteger large = new BigInteger("1000000000000000000000000000000000000000");
    testModelGetters(
        imgr.equal(imgr.makeVariable("x"), imgr.makeNumber(large)),
        imgr.makeVariable("x"),
        large,
        "x");
  }

  @Test
  public void testGetSmallIntegralRationals() throws SolverException, InterruptedException {
    requireIntegers();
    requireRationals();
    testModelGetters(
        rmgr.equal(rmgr.makeVariable("x"), rmgr.makeNumber(1)),
        rmgr.makeVariable("x"),
        BigInteger.valueOf(1),
        "x");
  }

  @Test
  public void testGetLargeIntegralRationals() throws SolverException, InterruptedException {
    requireIntegers();
    requireRationals();
    BigInteger large = new BigInteger("1000000000000000000000000000000000000000");
    testModelGetters(
        rmgr.equal(rmgr.makeVariable("x"), rmgr.makeNumber(large)),
        rmgr.makeVariable("x"),
        large,
        "x");
  }

  @Test
  public void testGetRationals() throws SolverException, InterruptedException {
    requireIntegers();
    requireRationals();
    for (String name : VARIABLE_NAMES) {
      testModelGetters(
          rmgr.equal(rmgr.makeVariable(name), rmgr.makeNumber(Rational.ofString("1/3"))),
          rmgr.makeVariable(name),
          Rational.ofString("1/3"),
          name);
    }
  }

  /** Test that different names are no problem for Bools in the model. */
  @Test
  public void testGetBooleans() throws SolverException, InterruptedException {
    // Some names are specifically chosen to test the Boolector model
    for (String name : VARIABLE_NAMES) {
      testModelGetters(bmgr.makeVariable(name), bmgr.makeBoolean(true), true, name);
    }
  }

  /** Test that different names are no problem for Bitvectors in the model. */
  @Test
  public void testGetBvs() throws SolverException, InterruptedException {
    requireBitvectors();
    // Some names are specificly chosen to test the Boolector model
    // Use 1 instead of 0 or max bv value, as solvers tend to use 0, min or max as default
    for (String name : VARIABLE_NAMES) {
      testModelGetters(
          bvmgr.equal(bvmgr.makeVariable(8, name), bvmgr.makeBitvector(8, 1)),
          bvmgr.makeBitvector(8, 1),
          BigInteger.ONE,
          name);
    }
  }

  /** Test that different names are no problem for Integers in the model. */
  @Test
  public void testGetInts() throws SolverException, InterruptedException {
    requireIntegers();
    for (String name : VARIABLE_NAMES) {
      testModelGetters(
          imgr.equal(imgr.makeVariable(name), imgr.makeNumber(1)),
          imgr.makeNumber(1),
          BigInteger.ONE,
          name);
    }
  }

  /** Test that different names are no problem for Bv UFs in the model. */
  @Test
  public void testGetBvUfs() throws SolverException, InterruptedException {
    requireBitvectors();
    assume()
        .withMessage("Yices uses a default value for the function and returns no mappings")
        .that(solver)
        .isNotEqualTo(Solvers.YICES2);
    // Some names are specifically chosen to test the Boolector model
    // Use 1 instead of 0 or max bv value, as solvers tend to use 0, min or max as default
    for (String ufName : VARIABLE_NAMES) {
      testModelGetters(
          bvmgr.equal(
              bvmgr.makeBitvector(8, 1),
              fmgr.declareAndCallUF(
                  ufName,
                  FormulaType.getBitvectorTypeWithSize(8),
                  ImmutableList.of(bvmgr.makeVariable(8, "var")))),
          bvmgr.makeBitvector(8, 1),
          BigInteger.ONE,
          ufName,
          false,
          null);
    }
  }

  /** Test that different names are no problem for int UFs in the model. */
  @Test
  public void testGetIntUfs() throws SolverException, InterruptedException {
    requireIntegers();
    // Some names are specificly chosen to test the Boolector model
    // Use 1 instead of 0 or max bv value, as solvers tend to use 0, min or max as default
    for (String ufName : VARIABLE_NAMES) {
      testModelGetters(
          bmgr.and(
              imgr.equal(imgr.makeVariable("var"), imgr.makeNumber(123)),
              imgr.equal(
                  imgr.makeNumber(1),
                  fmgr.declareAndCallUF(
                      ufName,
                      FormulaType.IntegerType,
                      ImmutableList.of(imgr.makeVariable("var"))))),
          imgr.makeNumber(1),
          BigInteger.ONE,
          ufName,
          false,
          ImmutableList.of(BigInteger.valueOf(123)));
    }
  }

  @Test
  public void testGetUFs() throws SolverException, InterruptedException {
    // Boolector does not support integers
    if (imgr != null) {
      IntegerFormula x =
          fmgr.declareAndCallUF("UF", IntegerType, ImmutableList.of(imgr.makeVariable("arg")));
      testModelGetters(
          bmgr.and(
              imgr.equal(x, imgr.makeNumber(1)),
              imgr.equal(imgr.makeVariable("arg"), imgr.makeNumber(123))),
          x,
          BigInteger.ONE,
          "UF",
          false,
          ImmutableList.of(BigInteger.valueOf(123)));
    } else {
      BitvectorFormula x =
          fmgr.declareAndCallUF(
              "UF",
              FormulaType.getBitvectorTypeWithSize(8),
              ImmutableList.of(bvmgr.makeVariable(8, "arg")));
      testModelGetters(
          bmgr.and(
              bvmgr.equal(x, bvmgr.makeBitvector(8, 1)),
              bvmgr.equal(bvmgr.makeVariable(8, "arg"), bvmgr.makeBitvector(8, 123))),
          x,
          BigInteger.ONE,
          "UF",
          false,
          ImmutableList.of(BigInteger.valueOf(123)));
    }
  }

  @Test
  public void testGetUFsWithMultipleAssignments() throws SolverException, InterruptedException {
    requireIntegers();

    List<BooleanFormula> constraints = new ArrayList<>();
    int num = 4;
    for (int i = 0; i < num; i++) {
      IntegerFormula arg1 = imgr.makeVariable("arg1" + i);
      IntegerFormula arg2 = imgr.makeVariable("arg2" + i);
      IntegerFormula arg3 = imgr.makeVariable("arg3" + i);
      IntegerFormula func = fmgr.declareAndCallUF("UF", IntegerType, arg1, arg2, arg3);
      constraints.add(imgr.equal(func, imgr.makeNumber(2 * i + 31)));
      constraints.add(imgr.equal(arg1, imgr.makeNumber(i)));
      constraints.add(imgr.equal(arg2, imgr.makeNumber(i + 17)));
      constraints.add(imgr.equal(arg3, imgr.makeNumber(i + 23)));
    }
    BooleanFormula constraint = bmgr.and(constraints);
    for (int i = 0; i < num; i++) {
      IntegerFormula func =
          fmgr.declareAndCallUF(
              "UF",
              IntegerType,
              imgr.makeVariable("arg1" + i),
              imgr.makeVariable("arg2" + i),
              imgr.makeVariable("arg3" + i));
      testModelGetters(
          constraint,
          func,
          BigInteger.valueOf(2 * i + 31),
          "UF",
          false,
          ImmutableList.of(
              BigInteger.valueOf(i), BigInteger.valueOf(i + 17), BigInteger.valueOf(i + 23)));
    }
  }

  @Test
  public void testGetUFwithMoreParams() throws Exception {
    assume()
        .withMessage("Yices uses a default value for the function and returns no mappings")
        .that(solver)
        .isNotEqualTo(Solvers.YICES2);
    // Boolector does not support integers
    if (imgr != null) {
      IntegerFormula x =
          fmgr.declareAndCallUF(
              "UF",
              IntegerType,
              ImmutableList.of(imgr.makeVariable("arg1"), imgr.makeVariable("arg2")));
      testModelGetters(imgr.equal(x, imgr.makeNumber(1)), x, BigInteger.ONE, "UF", false, null);
    } else {
      BitvectorFormula x =
          fmgr.declareAndCallUF(
              "UF",
              FormulaType.getBitvectorTypeWithSize(8),
              ImmutableList.of(bvmgr.makeVariable(8, "arg1"), bvmgr.makeVariable(8, "arg2")));
      testModelGetters(
          bvmgr.equal(x, bvmgr.makeBitvector(8, 1)), x, BigInteger.ONE, "UF", false, null);
    }
  }

  @Test
  public void testGetMultipleUFsWithInts() throws Exception {
    requireIntegers();
    IntegerFormula arg1 = imgr.makeVariable("arg1");
    IntegerFormula arg2 = imgr.makeVariable("arg2");
    FunctionDeclaration<IntegerFormula> declaration =
        fmgr.declareUF("UF", IntegerType, IntegerType);
    IntegerFormula app1 = fmgr.callUF(declaration, arg1);
    IntegerFormula app2 = fmgr.callUF(declaration, arg2);

    IntegerFormula one = imgr.makeNumber(1);
    IntegerFormula two = imgr.makeNumber(2);
    IntegerFormula three = imgr.makeNumber(3);
    IntegerFormula four = imgr.makeNumber(4);

    ImmutableList<ValueAssignment> expectedModel =
        ImmutableList.of(
            new ValueAssignment(
                arg1,
                three,
                imgr.equal(arg1, three),
                "arg1",
                BigInteger.valueOf(3),
                ImmutableList.of()),
            new ValueAssignment(
                arg2,
                four,
                imgr.equal(arg2, four),
                "arg2",
                BigInteger.valueOf(4),
                ImmutableList.of()),
            new ValueAssignment(
                fmgr.callUF(declaration, three),
                one,
                imgr.equal(fmgr.callUF(declaration, three), one),
                "UF",
                BigInteger.valueOf(1),
                ImmutableList.of(BigInteger.valueOf(3))),
            new ValueAssignment(
                fmgr.callUF(declaration, four),
                imgr.makeNumber(2),
                imgr.equal(fmgr.callUF(declaration, four), two),
                "UF",
                BigInteger.valueOf(2),
                ImmutableList.of(BigInteger.valueOf(4))));

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(
          bmgr.and(imgr.equal(app1, imgr.makeNumber(1)), imgr.equal(app2, imgr.makeNumber(2))));
      prover.push(imgr.equal(arg1, imgr.makeNumber(3)));
      prover.push(imgr.equal(arg2, imgr.makeNumber(4)));

      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        assertThat(m.evaluate(app1)).isEqualTo(BigInteger.ONE);
        assertThat(m.evaluate(app2)).isEqualTo(BigInteger.valueOf(2));
        assertThat(m).containsExactlyElementsIn(expectedModel);
      }
      assertThat(prover.getModelAssignments()).containsExactlyElementsIn(expectedModel);
    }
  }

  @Test
  public void testGetMultipleUFsWithBvs() throws Exception {
    requireBitvectors();
    BitvectorFormula arg1 = bvmgr.makeVariable(8, "arg1");
    BitvectorFormula arg2 = bvmgr.makeVariable(8, "arg2");
    FunctionDeclaration<BitvectorFormula> declaration =
        fmgr.declareUF(
            "UF", FormulaType.getBitvectorTypeWithSize(8), FormulaType.getBitvectorTypeWithSize(8));
    BitvectorFormula app1 = fmgr.callUF(declaration, arg1);
    BitvectorFormula app2 = fmgr.callUF(declaration, arg2);

    BitvectorFormula one = bvmgr.makeBitvector(8, 1);
    BitvectorFormula two = bvmgr.makeBitvector(8, 2);
    BitvectorFormula three = bvmgr.makeBitvector(8, 3);
    BitvectorFormula four = bvmgr.makeBitvector(8, 4);

    ImmutableList<ValueAssignment> expectedModel =
        ImmutableList.of(
            new ValueAssignment(
                arg1,
                three,
                bvmgr.equal(arg1, three),
                "arg1",
                BigInteger.valueOf(3),
                ImmutableList.of()),
            new ValueAssignment(
                arg2,
                four,
                bvmgr.equal(arg2, four),
                "arg2",
                BigInteger.valueOf(4),
                ImmutableList.of()),
            new ValueAssignment(
                fmgr.callUF(declaration, three),
                one,
                bvmgr.equal(fmgr.callUF(declaration, three), one),
                "UF",
                BigInteger.valueOf(1),
                ImmutableList.of(BigInteger.valueOf(3))),
            new ValueAssignment(
                fmgr.callUF(declaration, four),
                bvmgr.makeBitvector(8, 2),
                bvmgr.equal(fmgr.callUF(declaration, four), two),
                "UF",
                BigInteger.valueOf(2),
                ImmutableList.of(BigInteger.valueOf(4))));

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(
          bmgr.and(
              bvmgr.equal(app1, bvmgr.makeBitvector(8, 1)),
              bvmgr.equal(app2, bvmgr.makeBitvector(8, 2))));
      prover.push(bvmgr.equal(arg1, bvmgr.makeBitvector(8, 3)));
      prover.push(bvmgr.equal(arg2, bvmgr.makeBitvector(8, 4)));

      assertThat(prover).isSatisfiable();
      try (Model m = prover.getModel()) {
        assertThat(m.evaluate(app1)).isEqualTo(BigInteger.ONE);
        assertThat(m.evaluate(app2)).isEqualTo(BigInteger.valueOf(2));
        assertThat(m).containsExactlyElementsIn(expectedModel);
      }
      assertThat(prover.getModelAssignments()).containsExactlyElementsIn(expectedModel);
    }
  }

  @Test
  public void testGetMultipleUFsWithBvsWithMultipleArguments() throws Exception {
    requireBitvectors();
    BitvectorFormula arg1 = bvmgr.makeVariable(8, "arg1");
    BitvectorFormula arg2 = bvmgr.makeVariable(8, "arg2");
    BitvectorFormula arg3 = bvmgr.makeVariable(8, "arg3");
    BitvectorFormula arg4 = bvmgr.makeVariable(8, "arg4");
    FunctionDeclaration<BitvectorFormula> declaration =
        fmgr.declareUF(
            "UF",
            FormulaType.getBitvectorTypeWithSize(8),
            FormulaType.getBitvectorTypeWithSize(8),
            FormulaType.getBitvectorTypeWithSize(8));
    BitvectorFormula app1 = fmgr.callUF(declaration, arg1, arg2);
    BitvectorFormula app2 = fmgr.callUF(declaration, arg3, arg4);

    BitvectorFormula one = bvmgr.makeBitvector(8, 1);
    BitvectorFormula two = bvmgr.makeBitvector(8, 2);
    BitvectorFormula three = bvmgr.makeBitvector(8, 3);
    BitvectorFormula four = bvmgr.makeBitvector(8, 4);
    BitvectorFormula five = bvmgr.makeBitvector(8, 5);
    BitvectorFormula six = bvmgr.makeBitvector(8, 6);

    ImmutableList<ValueAssignment> expectedModel =
        ImmutableList.of(
            new ValueAssignment(
                arg1,
                three,
                bvmgr.equal(arg1, three),
                "arg1",
                BigInteger.valueOf(3),
                ImmutableList.of()),
            new ValueAssignment(
                arg2,
                four,
                bvmgr.equal(arg2, four),
                "arg2",
                BigInteger.valueOf(4),
                ImmutableList.of()),
            new ValueAssignment(
                arg3,
                five,
                bvmgr.equal(arg3, five),
                "arg3",
                BigInteger.valueOf(5),
                ImmutableList.of()),
            new ValueAssignment(
                arg4,
                six,
                bvmgr.equal(arg4, six),
                "arg4",
                BigInteger.valueOf(6),
                ImmutableList.of()),
            new ValueAssignment(
                fmgr.callUF(declaration, three, four),
                one,
                bvmgr.equal(fmgr.callUF(declaration, three, four), one),
                "UF",
                BigInteger.valueOf(1),
                ImmutableList.of(BigInteger.valueOf(3), BigInteger.valueOf(4))),
            new ValueAssignment(
                fmgr.callUF(declaration, five, six),
                bvmgr.makeBitvector(8, 2),
                bvmgr.equal(fmgr.callUF(declaration, five, six), two),
                "UF",
                BigInteger.valueOf(2),
                ImmutableList.of(BigInteger.valueOf(5), BigInteger.valueOf(6))));

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(
          bmgr.and(
              bvmgr.equal(app1, bvmgr.makeBitvector(8, 1)),
              bvmgr.equal(app2, bvmgr.makeBitvector(8, 2))));
      prover.push(bvmgr.equal(arg1, bvmgr.makeBitvector(8, 3)));
      prover.push(bvmgr.equal(arg2, bvmgr.makeBitvector(8, 4)));
      prover.push(bvmgr.equal(arg3, bvmgr.makeBitvector(8, 5)));
      prover.push(bvmgr.equal(arg4, bvmgr.makeBitvector(8, 6)));

      assertThat(prover).isSatisfiable();
      try (Model m = prover.getModel()) {
        assertThat(m.evaluate(app1)).isEqualTo(BigInteger.ONE);
        assertThat(m.evaluate(app2)).isEqualTo(BigInteger.valueOf(2));
        assertThat(m).containsExactlyElementsIn(expectedModel);
      }
      assertThat(prover.getModelAssignments()).containsExactlyElementsIn(expectedModel);
    }
  }

  // var = 1 & Exists boundVar . (boundVar = 0 & var = f(boundVar))
  @Test
  public void testQuantifiedUF() throws SolverException, InterruptedException {
    requireQuantifiers();
    requireIntegers();
    assume()
        .withMessage("Yices2 quantifier support is very limited at the moment")
        .that(solverToUse())
        .isNotEqualTo(Solvers.YICES2);
    assume()
        .withMessage(
            "CVC4 and CVC5 do not provide a direct model for UFs used in quantified context")
        .that(solverToUse())
        .isNoneOf(Solvers.CVC4, Solvers.CVC5);

    // create query: "(var == 1) && exists bound : (bound == 2 && var == func(bound))"
    // then check that the model contains an evaluation "func(2) := 1"
    IntegerFormula var = imgr.makeVariable("var");
    BooleanFormula varIsOne = imgr.equal(var, imgr.makeNumber(1));
    IntegerFormula boundVar = imgr.makeVariable("boundVar");
    BooleanFormula boundVarIsTwo = imgr.equal(boundVar, imgr.makeNumber(2));

    String func = "func";
    IntegerFormula funcAtTwo = fmgr.declareAndCallUF(func, IntegerType, imgr.makeNumber(2));
    IntegerFormula funcAtBoundVar = fmgr.declareAndCallUF(func, IntegerType, boundVar);

    BooleanFormula body = bmgr.and(boundVarIsTwo, imgr.equal(var, funcAtBoundVar));
    BooleanFormula f = bmgr.and(varIsOne, qmgr.exists(ImmutableList.of(boundVar), body));
    IntegerFormula one = imgr.makeNumber(1);

    ValueAssignment expectedValueAssignment =
        new ValueAssignment(
            funcAtTwo,
            one,
            imgr.equal(funcAtTwo, one),
            func,
            BigInteger.ONE,
            ImmutableList.of(BigInteger.TWO));

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(f);
      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        for (@SuppressWarnings("unused") ValueAssignment assignment : m) {
          // Check that we can iterate through with no crashes.
        }
        assertThat(m).contains(expectedValueAssignment);
      }
    }
  }

  // var = 1 & boundVar = 1 & Exists boundVar . (boundVar = 0 & var = func(boundVar))
  @Test
  public void testQuantifiedUF2() throws SolverException, InterruptedException {
    requireQuantifiers();
    requireIntegers();
    assume()
        .withMessage("Yices2 quantifier support is very limited at the moment")
        .that(solverToUse())
        .isNotEqualTo(Solvers.YICES2);
    assume()
        .withMessage(
            "CVC4 and CVC5 do not provide a direct model for UFs used in quantified context")
        .that(solverToUse())
        .isNoneOf(Solvers.CVC4, Solvers.CVC5);

    IntegerFormula var = imgr.makeVariable("var");
    BooleanFormula varIsOne = imgr.equal(var, imgr.makeNumber(1));
    IntegerFormula boundVar = imgr.makeVariable("boundVar");
    BooleanFormula boundVarIsZero = imgr.equal(boundVar, imgr.makeNumber(0));
    BooleanFormula boundVarIsOne = imgr.equal(boundVar, imgr.makeNumber(1));

    String func = "func";
    IntegerFormula funcAtZero = fmgr.declareAndCallUF(func, IntegerType, imgr.makeNumber(0));
    IntegerFormula funcAtBoundVar = fmgr.declareAndCallUF(func, IntegerType, boundVar);

    BooleanFormula body = bmgr.and(boundVarIsZero, imgr.equal(var, funcAtBoundVar));
    BooleanFormula f =
        bmgr.and(varIsOne, boundVarIsOne, qmgr.exists(ImmutableList.of(boundVar), body));
    IntegerFormula one = imgr.makeNumber(1);

    ValueAssignment expectedValueAssignment =
        new ValueAssignment(
            funcAtZero,
            one,
            imgr.equal(funcAtZero, one),
            func,
            BigInteger.ONE,
            ImmutableList.of(BigInteger.ZERO));

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(f);
      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        for (@SuppressWarnings("unused") ValueAssignment assignment : m) {
          // Check that we can iterate through with no crashes.
        }
        assertThat(m).contains(expectedValueAssignment);
      }
    }
  }

  // x = 5 & y = 6 & Exists v . (v = 10 & x = func(v)) & Exists v . (v = 11 & y = func(v))
  @Test
  public void testQuantifiedUF3() throws SolverException, InterruptedException {
    requireQuantifiers();
    requireIntegers();
    assume()
        .withMessage("Yices2 quantifier support is very limited at the moment")
        .that(solverToUse())
        .isNotEqualTo(Solvers.YICES2);
    assume()
        .withMessage(
            "CVC4 and CVC5 do not provide a direct model for UFs used in quantified context")
        .that(solverToUse())
        .isNoneOf(Solvers.CVC4, Solvers.CVC5);

    IntegerFormula num5 = imgr.makeNumber(5);
    IntegerFormula num6 = imgr.makeNumber(6);
    IntegerFormula num10 = imgr.makeNumber(10);
    IntegerFormula num11 = imgr.makeNumber(11);
    IntegerFormula x = imgr.makeVariable("x");
    BooleanFormula xIs5 = imgr.equal(x, num5);
    IntegerFormula y = imgr.makeVariable("y");
    BooleanFormula yIs6 = imgr.equal(y, num6);
    IntegerFormula v = imgr.makeVariable("v");
    BooleanFormula vIs10 = imgr.equal(v, num10);
    BooleanFormula vIs11 = imgr.equal(v, num11);

    String func = "func";
    IntegerFormula funcAt10 = fmgr.declareAndCallUF(func, IntegerType, num10);
    IntegerFormula funcAt11 = fmgr.declareAndCallUF(func, IntegerType, num11);
    IntegerFormula funcAtV = fmgr.declareAndCallUF(func, IntegerType, v);

    BooleanFormula body10 = bmgr.and(vIs10, imgr.equal(x, funcAtV));
    BooleanFormula body11 = bmgr.and(vIs11, imgr.equal(y, funcAtV));
    BooleanFormula f =
        bmgr.and(
            xIs5,
            yIs6,
            qmgr.exists(ImmutableList.of(v), body10),
            qmgr.exists(ImmutableList.of(v), body11));

    ValueAssignment expectedAssignmentFuncAt10 =
        new ValueAssignment(
            funcAt10,
            num5,
            imgr.equal(funcAt10, num5),
            func,
            BigInteger.valueOf(5),
            ImmutableList.of(BigInteger.valueOf(10)));
    ValueAssignment expectedAssignmentFuncAt11 =
        new ValueAssignment(
            funcAt11,
            num6,
            imgr.equal(funcAt10, num6),
            func,
            BigInteger.valueOf(6),
            ImmutableList.of(BigInteger.valueOf(11)));

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(f);
      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        for (@SuppressWarnings("unused") ValueAssignment assignment : m) {
          // Check that we can iterate through with no crashes.
        }
        assertThat(m).containsAtLeast(expectedAssignmentFuncAt10, expectedAssignmentFuncAt11);
      }
    }
  }

  @Test
  public void testGetBitvectors() throws SolverException, InterruptedException {
    requireBitvectors();
    if (solver == Solvers.BOOLECTOR) {
      // Boolector uses bitvecs length 1 as bools
      testModelGetters(
          bvmgr.equal(bvmgr.makeVariable(2, "x"), bvmgr.makeBitvector(2, BigInteger.ONE)),
          bvmgr.makeVariable(2, "x"),
          BigInteger.ONE,
          "x");
    } else {
      testModelGetters(
          bvmgr.equal(bvmgr.makeVariable(1, "x"), bvmgr.makeBitvector(1, BigInteger.ONE)),
          bvmgr.makeVariable(1, "x"),
          BigInteger.ONE,
          "x");
    }
  }

  @Test
  public void testGetString() throws SolverException, InterruptedException {
    requireStrings();
    for (String word : new String[] {"", "a", "abc", "1", "123", "-abc", "\"test\"", "\""}) {
      testModelGetters(
          smgr.equal(smgr.makeVariable("x"), smgr.makeString(word)),
          smgr.makeVariable("x"),
          word,
          "x");
    }
  }

  @Test
  public void testGetModelAssignments() throws SolverException, InterruptedException {
    if (imgr != null) {
      testModelIterator(
          bmgr.and(
              imgr.equal(imgr.makeVariable("x"), imgr.makeNumber(1)),
              imgr.equal(imgr.makeVariable("x"), imgr.makeVariable("y"))));
    } else {
      testModelIterator(
          bmgr.and(
              bvmgr.equal(bvmgr.makeVariable(8, "x"), bvmgr.makeBitvector(8, 1)),
              bvmgr.equal(bvmgr.makeVariable(8, "x"), bvmgr.makeVariable(8, "y"))));
    }
  }

  @Test
  public void testEmptyStackModel() throws SolverException, InterruptedException {
    if (imgr != null) {
      try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
        assertThat(prover).isSatisfiable();
        try (Model m = prover.getModel()) {
          assertThat(m.evaluate(imgr.makeNumber(123))).isEqualTo(BigInteger.valueOf(123));
          assertThat(m.evaluate(bmgr.makeBoolean(true))).isTrue();
          assertThat(m.evaluate(bmgr.makeBoolean(false))).isFalse();
          if (SOLVERS_WITH_PARTIAL_MODEL.contains(solver)) {
            // partial model should not return an evaluation
            assertThat(m.evaluate(imgr.makeVariable("y"))).isNull();
          } else {
            assertThat(m.evaluate(imgr.makeVariable("y"))).isNotNull();
          }
        }
      }
    } else {
      try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
        assertThat(prover).isSatisfiable();
        try (Model m = prover.getModel()) {
          assertThat(m.evaluate(bvmgr.makeBitvector(8, 123))).isEqualTo(BigInteger.valueOf(123));
          assertThat(m.evaluate(bmgr.makeBoolean(true))).isTrue();
          assertThat(m.evaluate(bmgr.makeBoolean(false))).isFalse();
          if (SOLVERS_WITH_PARTIAL_MODEL.contains(solver)) {
            // partial model should not return an evaluation
            assertThat(m.evaluate(bvmgr.makeVariable(8, "y"))).isNull();
          } else {
            assertThat(m.evaluate(bvmgr.makeVariable(8, "y"))).isNotNull();
          }
        }
      }
    }
  }

  @Test
  public void testNonExistantSymbol() throws SolverException, InterruptedException {
    if (imgr != null) {
      try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
        prover.push(bmgr.makeBoolean(true));
        assertThat(prover).isSatisfiable();

        try (Model m = prover.getModel()) {
          if (SOLVERS_WITH_PARTIAL_MODEL.contains(solver)) {
            // partial model should not return an evaluation
            assertThat(m.evaluate(imgr.makeVariable("y"))).isNull();
          } else {
            assertThat(m.evaluate(imgr.makeVariable("y"))).isNotNull();
          }
        }
      }
    } else {
      try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
        prover.push(bmgr.makeBoolean(true));
        assertThat(prover).isSatisfiable();

        try (Model m = prover.getModel()) {
          if (SOLVERS_WITH_PARTIAL_MODEL.contains(solver)) {
            // partial model should not return an evaluation
            assertThat(m.evaluate(bvmgr.makeVariable(8, "y"))).isNull();
          } else {
            assertThat(m.evaluate(bvmgr.makeVariable(8, "y"))).isNotNull();
          }
        }
      }
    }
  }

  @Test
  public void testPartialModels() throws SolverException, InterruptedException {
    assume()
        .withMessage("As of now, only Z3 and Princess support partial models")
        .that(solver)
        .isIn(SOLVERS_WITH_PARTIAL_MODEL);
    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      IntegerFormula x = imgr.makeVariable("x");
      prover.push(imgr.equal(x, x));
      assertThat(prover).isSatisfiable();
      try (Model m = prover.getModel()) {
        assertThat(m.evaluate(x)).isEqualTo(null);
        assertThat(m).isEmpty();
      }
    }
  }

  @Test
  public void testPartialModels2() throws SolverException, InterruptedException {
    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      if (imgr != null) {
        IntegerFormula x = imgr.makeVariable("x");
        prover.push(imgr.greaterThan(x, imgr.makeNumber(0)));
        assertThat(prover).isSatisfiable();
        try (Model m = prover.getModel()) {
          assertThat(m.evaluate(x)).isEqualTo(BigInteger.ONE);
          // it works now, but maybe the model "x=1" for the constraint "x>0" is not valid for new
          // solvers.
        }
      } else {
        BitvectorFormula x = bvmgr.makeVariable(8, "x");
        prover.push(bvmgr.greaterThan(x, bvmgr.makeBitvector(8, 0), true));
        assertThat(prover).isSatisfiable();
        try (Model m = prover.getModel()) {
          if (solver == Solvers.BOOLECTOR) {
            assertThat(m.evaluate(x)).isEqualTo(BigInteger.valueOf(64));
          } else if (solver == Solvers.BITWUZLA) {
            assertThat(m.evaluate(x)).isEqualTo(BigInteger.valueOf(127));
          } else {
            assertThat(m.evaluate(x)).isEqualTo(BigInteger.ONE);
          }
          // it works now, but maybe the model "x=1" for the constraint "x>0" is not valid for new
          // solvers.
          // Can confirm ;D Boolector/Bitwuzla like to take the "max" values for bitvectors
          // instead of the min; as a result Boolector returns 64, and Bitwuzla (since 0.11.0)
          // returns 127
        }
      }
    }
  }

  @Test
  public void testPartialModelsUF() throws SolverException, InterruptedException {
    assume()
        .withMessage("Solver %s does not support partial model evaluation", solverToUse())
        .that(solverToUse())
        .isIn(SOLVERS_WITH_PARTIAL_MODEL);
    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      IntegerFormula x = imgr.makeVariable("x");
      IntegerFormula f = fmgr.declareAndCallUF("f", IntegerType, x);

      prover.push(imgr.equal(x, imgr.makeNumber(1)));
      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        assertThat(m.evaluate(f)).isEqualTo(null);
      }
    }
  }

  @Test
  public void testEvaluatingConstants() throws SolverException, InterruptedException {
    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(bmgr.makeVariable("b"));
      assertThat(prover.isUnsat()).isFalse();
      try (Model m = prover.getModel()) {
        if (imgr != null) {
          assertThat(m.evaluate(imgr.makeNumber(0))).isEqualTo(BigInteger.ZERO);
          assertThat(m.evaluate(imgr.makeNumber(1))).isEqualTo(BigInteger.ONE);
          assertThat(m.evaluate(imgr.makeNumber(100))).isEqualTo(BigInteger.valueOf(100));
          assertThat(m.evaluate(bmgr.makeBoolean(true))).isTrue();
          assertThat(m.evaluate(bmgr.makeBoolean(false))).isFalse();
        }
        if (bvmgr != null) {
          if (solver == Solvers.BOOLECTOR) {
            for (int i : new int[] {2, 4, 8, 32, 64, 1000}) {
              assertThat(m.evaluate(bvmgr.makeBitvector(i, 0))).isEqualTo(BigInteger.ZERO);
              assertThat(m.evaluate(bvmgr.makeBitvector(i, 1))).isEqualTo(BigInteger.ONE);
            }
          } else {
            for (int i : new int[] {1, 2, 4, 8, 32, 64, 1000}) {
              assertThat(m.evaluate(bvmgr.makeBitvector(i, 0))).isEqualTo(BigInteger.ZERO);
              assertThat(m.evaluate(bvmgr.makeBitvector(i, 1))).isEqualTo(BigInteger.ONE);
            }
          }
        }
      }
    }
  }

  @Test
  public void testEvaluatingConstantsWithOperation() throws SolverException, InterruptedException {
    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(bmgr.makeVariable("b"));
      assertThat(prover.isUnsat()).isFalse();
      try (Model m = prover.getModel()) {
        if (imgr != null) {
          assertThat(m.evaluate(imgr.add(imgr.makeNumber(45), imgr.makeNumber(55))))
              .isEqualTo(BigInteger.valueOf(100));
          assertThat(m.evaluate(imgr.subtract(imgr.makeNumber(123), imgr.makeNumber(23))))
              .isEqualTo(BigInteger.valueOf(100));
          assertThat(m.evaluate(bmgr.and(bmgr.makeBoolean(true), bmgr.makeBoolean(true)))).isTrue();
        }
        if (bvmgr != null) {
          if (solver == Solvers.BOOLECTOR) {
            for (int i : new int[] {2, 4, 8, 32, 64, 1000}) {
              BitvectorFormula zero = bvmgr.makeBitvector(i, 0);
              BitvectorFormula one = bvmgr.makeBitvector(i, 1);
              assertThat(m.evaluate(bvmgr.add(zero, zero))).isEqualTo(BigInteger.ZERO);
              assertThat(m.evaluate(bvmgr.add(zero, one))).isEqualTo(BigInteger.ONE);
              assertThat(m.evaluate(bvmgr.subtract(one, one))).isEqualTo(BigInteger.ZERO);
              assertThat(m.evaluate(bvmgr.subtract(one, zero))).isEqualTo(BigInteger.ONE);
            }
          } else {
            for (int i : new int[] {1, 2, 4, 8, 32, 64, 1000}) {
              BitvectorFormula zero = bvmgr.makeBitvector(i, 0);
              BitvectorFormula one = bvmgr.makeBitvector(i, 1);
              assertThat(m.evaluate(bvmgr.add(zero, zero))).isEqualTo(BigInteger.ZERO);
              assertThat(m.evaluate(bvmgr.add(zero, one))).isEqualTo(BigInteger.ONE);
              assertThat(m.evaluate(bvmgr.subtract(one, one))).isEqualTo(BigInteger.ZERO);
              assertThat(m.evaluate(bvmgr.subtract(one, zero))).isEqualTo(BigInteger.ONE);
            }
          }
        }
      }
    }
  }

  @Test
  public void testNonVariableValues() throws SolverException, InterruptedException {
    requireArrays();
    requireArrayModel();
    requireIntegers();

    ArrayFormula<IntegerFormula, IntegerFormula> array1 =
        amgr.makeArray("array", IntegerType, IntegerType);

    IntegerFormula selected = amgr.select(array1, imgr.makeNumber(1));
    BooleanFormula selectEq0 = imgr.equal(selected, imgr.makeNumber(0));
    // Note that store is not an assignment that works beyond the section where you put it!
    IntegerFormula select1Store7in1 =
        amgr.select(amgr.store(array1, imgr.makeNumber(1), imgr.makeNumber(7)), imgr.makeNumber(1));
    BooleanFormula selectStoreEq1 = imgr.equal(select1Store7in1, imgr.makeNumber(1));

    IntegerFormula select1Store7in1store7in2 =
        amgr.select(
            amgr.store(
                amgr.store(array1, imgr.makeNumber(2), imgr.makeNumber(7)),
                imgr.makeNumber(1),
                imgr.makeNumber(7)),
            imgr.makeNumber(1));
    IntegerFormula select1Store1in1 =
        amgr.select(amgr.store(array1, imgr.makeNumber(1), imgr.makeNumber(1)), imgr.makeNumber(1));
    IntegerFormula arithIs7 =
        imgr.add(imgr.add(imgr.makeNumber(5), select1Store1in1), select1Store1in1);

    // (arr[1] = 7)[1] = 1 -> ...
    // false -> doesn't matter
    BooleanFormula assert1 = bmgr.implication(selectStoreEq1, selectEq0);
    // (arr[1] = 7)[1] != 1 -> ((arr[2] = 7)[1] = 7)[1] = 7 is true
    BooleanFormula assert2 =
        bmgr.implication(bmgr.not(selectStoreEq1), imgr.equal(select1Store7in1store7in2, arithIs7));

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      // make the right part of the impl in assert1 fail such that the left is negated
      prover.push(bmgr.not(selectEq0));
      prover.push(assert1);
      prover.push(assert2);

      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        for (@SuppressWarnings("unused") ValueAssignment assignment : m) {
          // Check that we can iterate through with no crashes.
        }
        assertThat(m.evaluate(select1Store7in1)).isEqualTo(BigInteger.valueOf(7));
        assertThat(m.evaluate(select1Store7in1store7in2)).isEqualTo(BigInteger.valueOf(7));
        assertThat(m.evaluate(selected)).isNotEqualTo(BigInteger.valueOf(0));
        assertThat(m.evaluate(arithIs7)).isEqualTo(BigInteger.valueOf(7));
      }
    }
  }

  @Test
  public void testNonVariableValues2() throws SolverException, InterruptedException {
    requireArrays();
    requireArrayModel();
    requireIntegers();

    ArrayFormula<IntegerFormula, IntegerFormula> array1 =
        amgr.makeArray("array", IntegerType, IntegerType);

    IntegerFormula selected = amgr.select(array1, imgr.makeNumber(1));
    BooleanFormula selectEq0 = imgr.equal(selected, imgr.makeNumber(0));
    // Note that store is not an assignment that works beyond the section where you put it!
    IntegerFormula select1Store7in1 =
        amgr.select(amgr.store(array1, imgr.makeNumber(1), imgr.makeNumber(7)), imgr.makeNumber(1));
    BooleanFormula selectStoreEq1 = imgr.equal(select1Store7in1, imgr.makeNumber(1));

    IntegerFormula select1Store7in1store3in1 =
        amgr.select(
            amgr.store(
                amgr.store(array1, imgr.makeNumber(1), imgr.makeNumber(3)),
                imgr.makeNumber(1),
                imgr.makeNumber(7)),
            imgr.makeNumber(1));
    IntegerFormula select1Store1in1 =
        amgr.select(amgr.store(array1, imgr.makeNumber(1), imgr.makeNumber(1)), imgr.makeNumber(1));
    IntegerFormula arithIs7 =
        imgr.add(imgr.add(imgr.makeNumber(5), select1Store1in1), select1Store1in1);

    // (arr[1] = 7)[1] = 1 -> ...
    // false -> doesn't matter
    BooleanFormula assert1 = bmgr.implication(selectStoreEq1, selectEq0);
    // (arr[1] = 7)[1] != 1 -> ((arr[1] = 3)[1] = 7)[1] = 7 is true
    BooleanFormula assert2 =
        bmgr.implication(bmgr.not(selectStoreEq1), imgr.equal(select1Store7in1store3in1, arithIs7));

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      // make the right part of the impl in assert1 fail such that the left is negated
      prover.push(bmgr.not(selectEq0));
      prover.push(assert1);
      prover.push(assert2);

      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        for (@SuppressWarnings("unused") ValueAssignment assignment : m) {
          // Check that we can iterate through with no crashes.
        }
        assertThat(m.evaluate(select1Store7in1)).isEqualTo(BigInteger.valueOf(7));
        assertThat(m.evaluate(select1Store7in1store3in1)).isEqualTo(BigInteger.valueOf(7));
        assertThat(m.evaluate(selected)).isNotEqualTo(BigInteger.valueOf(0));
        assertThat(m.evaluate(arithIs7)).isEqualTo(BigInteger.valueOf(7));
      }
    }
  }

  @Test
  public void testGetIntArrays() throws SolverException, InterruptedException {
    requireArrays();
    requireArrayModel();
    requireIntegers();

    ArrayFormula<IntegerFormula, IntegerFormula> array =
        amgr.makeArray("array", IntegerType, IntegerType);
    ArrayFormula<IntegerFormula, IntegerFormula> updated =
        amgr.store(array, imgr.makeNumber(1), imgr.makeNumber(1));
    IntegerFormula selected = amgr.select(updated, imgr.makeNumber(1));

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(imgr.equal(selected, imgr.makeNumber(1)));

      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        for (@SuppressWarnings("unused") ValueAssignment assignment : m) {
          // Check that we can iterate through with no crashes.
        }
        assertThat(m.evaluate(selected)).isEqualTo(BigInteger.ONE);

        // check that model evaluation applies formula simplification or constant propagation.
        ArrayFormula<IntegerFormula, IntegerFormula> stored = array;
        for (int i = 0; i < 10; i++) {
          stored = amgr.store(stored, imgr.makeNumber(i), imgr.makeNumber(i));
          // zero is the inner element of array
          assertThat(m.evaluate(amgr.select(stored, imgr.makeNumber(0))))
              .isEqualTo(BigInteger.ZERO);
          // i is the outer element of array
          assertThat(m.evaluate(amgr.select(stored, imgr.makeNumber(i))))
              .isEqualTo(BigInteger.valueOf(i));
        }
      }
    }
  }

  @Test
  public void testGetArrays2() throws SolverException, InterruptedException {
    requireParser();
    requireArrays();
    requireArrayModel();
    requireBitvectors();

    ArrayFormula<BitvectorFormula, BitvectorFormula> array =
        amgr.makeArray(
            "array",
            FormulaType.getBitvectorTypeWithSize(8),
            FormulaType.getBitvectorTypeWithSize(8));
    ArrayFormula<BitvectorFormula, BitvectorFormula> updated =
        amgr.store(array, bvmgr.makeBitvector(8, 1), bvmgr.makeBitvector(8, 1));

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(
          bvmgr.equal(amgr.select(updated, bvmgr.makeBitvector(8, 1)), bvmgr.makeBitvector(8, 1)));

      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        for (@SuppressWarnings("unused") ValueAssignment assignment : m) {
          // Check that we can iterate through with no crashes.
        }
        assertThat(m.evaluate(amgr.select(updated, bvmgr.makeBitvector(8, 1))))
            .isEqualTo(BigInteger.ONE);
      }
    }
  }

  @Test
  public void testGetArrays6() throws SolverException, InterruptedException {
    requireArrays();
    requireIntegers();
    requireArrayModel();
    requireParser();

    BooleanFormula f =
        mgr.parse(
            """
            (declare-fun |pi@2| () Int)
            (declare-fun *unsigned_int@1 () (Array Int Int))
            (declare-fun |z2@2| () Int)
            (declare-fun |z1@2| () Int)
            (declare-fun |t@2| () Int)
            (declare-fun |__ADDRESS_OF_t| () Int)
            (declare-fun *char@1 () (Array Int Int))
            (assert\
                (and (= |t@2| 50)\
                    (not (<= |__ADDRESS_OF_t| 0))\
                    (= |z1@2| |__ADDRESS_OF_t|)\
                    (= (select *char@1 |__ADDRESS_OF_t|) |t@2|)\
                    (= |z2@2| |z1@2|)\
                    (= |pi@2| |z2@2|)\
                    (not (= (select *unsigned_int@1 |pi@2|) 50))))\
            """);

    testModelIterator(f);
  }

  @Test
  public void testGetArrays3IntegerNoParsing() throws SolverException, InterruptedException {
    requireIntegers();
    requireArrays();
    requireArrayModel();

    // (= (select (select (select arr 5) 3) 1) x)
    // (= x 123)"
    ArrayFormulaType<IntegerFormula, IntegerFormula> innerType =
        FormulaType.getArrayType(IntegerType, IntegerType);
    ArrayFormulaType<IntegerFormula, ArrayFormula<IntegerFormula, IntegerFormula>> middleType =
        FormulaType.getArrayType(IntegerType, innerType);
    ArrayFormulaType<
            IntegerFormula,
            ArrayFormula<IntegerFormula, ArrayFormula<IntegerFormula, IntegerFormula>>>
        type = FormulaType.getArrayType(IntegerType, middleType);

    IntegerFormula num1 = imgr.makeNumber(1);
    IntegerFormula num3 = imgr.makeNumber(3);
    IntegerFormula num5 = imgr.makeNumber(5);
    IntegerFormula num123 = imgr.makeNumber(123);
    IntegerFormula x = imgr.makeVariable("x");
    ArrayFormula<
            IntegerFormula,
            ArrayFormula<IntegerFormula, ArrayFormula<IntegerFormula, IntegerFormula>>>
        arr = amgr.makeArray("arr", type);

    BooleanFormula f =
        bmgr.and(
            imgr.equal(x, amgr.select(amgr.select(amgr.select(arr, num5), num3), num1)),
            imgr.equal(x, num123));

    testModelIterator(f);
    testModelGetters(f, imgr.makeVariable("x"), BigInteger.valueOf(123), "x");
    ArrayFormulaType<
            IntegerFormula,
            ArrayFormula<IntegerFormula, ArrayFormula<IntegerFormula, IntegerFormula>>>
        arrType =
            FormulaType.getArrayType(
                IntegerType, FormulaType.getArrayType(IntegerType, ARRAY_TYPE_INT_INT));
    testModelGetters(
        f,
        amgr.select(
            amgr.select(
                amgr.select(amgr.makeArray("arr", arrType), imgr.makeNumber(5)),
                imgr.makeNumber(3)),
            imgr.makeNumber(1)),
        BigInteger.valueOf(123),
        "arr",
        true,
        ImmutableList.of(BigInteger.valueOf(5), BigInteger.valueOf(3), BigInteger.ONE));
  }

  @Test
  public void testGetArrays3BitvectorNoParsing() throws SolverException, InterruptedException {
    requireBitvectors();
    requireArrays();
    requireArrayModel();

    assume()
        .withMessage("Boolector supports bitvector arrays only")
        .that(solverToUse())
        .isNotEqualTo(Solvers.BOOLECTOR);
    assume()
        .withMessage(
            "Yices2 does not report any specific element value for the array, "
                + "but reports only default 123")
        .that(solverToUse())
        .isNotEqualTo(Solvers.YICES2);
    assume()
        .withMessage("SmtInterpol uses default values for the array")
        .that(solverToUse())
        .isNotEqualTo(Solvers.SMTINTERPOL);

    // (= (select (select (select arr 5) 3) 1) x)
    // (= x 123)"
    BitvectorType bvType = getBitvectorTypeWithSize(32);
    ArrayFormulaType<BitvectorFormula, BitvectorFormula> innerType =
        FormulaType.getArrayType(bvType, bvType);
    ArrayFormulaType<BitvectorFormula, ArrayFormula<BitvectorFormula, BitvectorFormula>>
        middleType = FormulaType.getArrayType(bvType, innerType);
    ArrayFormulaType<
            BitvectorFormula,
            ArrayFormula<BitvectorFormula, ArrayFormula<BitvectorFormula, BitvectorFormula>>>
        type = FormulaType.getArrayType(bvType, middleType);

    BitvectorFormula num1 = bvmgr.makeBitvector(32, 1);
    BitvectorFormula num3 = bvmgr.makeBitvector(32, 3);
    BitvectorFormula num5 = bvmgr.makeBitvector(32, 5);
    BitvectorFormula num123 = bvmgr.makeBitvector(32, 123);
    BitvectorFormula x = bvmgr.makeVariable(32, "x");
    ArrayFormula<
            BitvectorFormula,
            ArrayFormula<BitvectorFormula, ArrayFormula<BitvectorFormula, BitvectorFormula>>>
        arr = amgr.makeArray("arr", type);

    BooleanFormula f =
        bmgr.and(
            bvmgr.equal(x, amgr.select(amgr.select(amgr.select(arr, num5), num3), num1)),
            bvmgr.equal(x, num123));

    testModelIterator(f);
    testModelGetters(f, bvmgr.makeVariable(32, "x"), BigInteger.valueOf(123), "x");
    ArrayFormulaType<
            BitvectorFormula,
            ArrayFormula<BitvectorFormula, ArrayFormula<BitvectorFormula, BitvectorFormula>>>
        arrType =
            FormulaType.getArrayType(
                bvType, FormulaType.getArrayType(bvType, ARRAY_TYPE_BV32_BV32));
    testModelGetters(
        f,
        amgr.select(
            amgr.select(
                amgr.select(amgr.makeArray("arr", arrType), bvmgr.makeBitvector(32, 5)),
                bvmgr.makeBitvector(32, 3)),
            bvmgr.makeBitvector(32, 1)),
        BigInteger.valueOf(123),
        "arr",
        true,
        ImmutableList.of(BigInteger.valueOf(5), BigInteger.valueOf(3), BigInteger.ONE));
  }

  @Test
  public void testGetArrays3() throws SolverException, InterruptedException {
    requireParser();
    requireIntegers();
    requireArrays();
    requireArrayModel();

    // create formula for "arr[5][3][1]==x && x==123"
    BooleanFormula f =
        mgr.parse(
            """
            (declare-fun x () Int)
            (declare-fun arr () (Array Int (Array Int (Array Int Int))))
            (assert (and\
                (= (select (select (select arr 5) 3) 1) x)\
                (= x 123)\
            ))\
            """);

    testModelIterator(f);
    testModelGetters(f, imgr.makeVariable("x"), BigInteger.valueOf(123), "x");
    ArrayFormulaType<
            IntegerFormula,
            ArrayFormula<IntegerFormula, ArrayFormula<IntegerFormula, IntegerFormula>>>
        arrType =
            FormulaType.getArrayType(
                IntegerType, FormulaType.getArrayType(IntegerType, ARRAY_TYPE_INT_INT));
    testModelGetters(
        f,
        amgr.select(
            amgr.select(
                amgr.select(amgr.makeArray("arr", arrType), imgr.makeNumber(5)),
                imgr.makeNumber(3)),
            imgr.makeNumber(1)),
        BigInteger.valueOf(123),
        "arr",
        true,
        ImmutableList.of(BigInteger.valueOf(5), BigInteger.valueOf(3), BigInteger.ONE));
  }

  @Test
  public void testGetArrays4() throws SolverException, InterruptedException {
    requireParser();
    requireIntegers();
    requireArrays();
    requireArrayModel();

    // create formula for "arr[5]==x && x==123"
    BooleanFormula f =
        mgr.parse(
            """
            (declare-fun x () Int)
            (declare-fun arr () (Array Int Int))
            (assert (and\
                (= (select arr 5) x)\
                (= x 123)\
            ))\
            """);

    testModelIterator(f);
    testModelGetters(f, imgr.makeVariable("x"), BigInteger.valueOf(123), "x");
    testModelGetters(
        f,
        amgr.select(amgr.makeArray("arr", ARRAY_TYPE_INT_INT), imgr.makeNumber(5)),
        BigInteger.valueOf(123),
        "arr",
        true,
        ImmutableList.of(BigInteger.valueOf(5)));
  }

  @Test
  public void testGetArrays4invalid() throws SolverException, InterruptedException {
    requireParser();
    requireArrays();
    requireArrayModel();
    requireIntegers();

    // create formula for "arr[5]==x && x==123"
    BooleanFormula f =
        mgr.parse(
            """
            (declare-fun x () Int)
            (declare-fun arr () (Array Int Int))
            (assert (and\
                (= (select arr 5) x)\
                (= x 123)\
            ))\
            """);

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(f);
      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        assertThrows(
            IllegalArgumentException.class,
            () -> m.evaluate(amgr.makeArray("arr", ARRAY_TYPE_INT_INT)));
      }
    }
  }

  @Test
  public void testGetArrays5() throws SolverException, InterruptedException {
    requireParser();
    requireArrays();
    requireArrayModel();
    requireIntegers();

    // create formula for "arr[5:6]==[x,x] && x==123"
    BooleanFormula f =
        mgr.parse(
            """
            (declare-fun x () Int)
            (declare-fun arr () (Array Int Int))
            (assert (and\
                (= (select (store arr 6 x) 5) x)\
                (= x 123)\
            ))\
            """);

    testModelIterator(f);
    testModelGetters(f, imgr.makeVariable("x"), BigInteger.valueOf(123), "x");
    testModelGetters(
        f,
        amgr.select(amgr.makeArray("arr", ARRAY_TYPE_INT_INT), imgr.makeNumber(5)),
        BigInteger.valueOf(123),
        "arr",
        true,
        ImmutableList.of(BigInteger.valueOf(5)));
  }

  @Test
  public void testGetArrays5b() throws SolverException, InterruptedException {
    requireParser();
    requireIntegers();
    requireArrays();
    requireArrayModel();

    // create formula for "arr[5]==x && arr[6]==x && x==123"
    BooleanFormula f =
        mgr.parse(
            """
            (declare-fun x () Int)
            (declare-fun arrgh () (Array Int Int))
            (declare-fun ahoi () (Array Int Int))
            (assert (and\
                (= (select arrgh 5) x)\
                (= (select arrgh 6) x)\
                (= x 123)\
                (= (select (store ahoi 66 x) 55) x)\
            ))\
            """);

    testModelIterator(f);
    testModelGetters(f, imgr.makeVariable("x"), BigInteger.valueOf(123), "x");
    testModelGetters(
        f,
        amgr.select(amgr.makeArray("arrgh", ARRAY_TYPE_INT_INT), imgr.makeNumber(5)),
        BigInteger.valueOf(123),
        "arrgh",
        true,
        ImmutableList.of(BigInteger.valueOf(5)));
    testModelGetters(
        f,
        amgr.select(amgr.makeArray("arrgh", ARRAY_TYPE_INT_INT), imgr.makeNumber(6)),
        BigInteger.valueOf(123),
        "arrgh",
        true,
        ImmutableList.of(BigInteger.valueOf(6)));
    testModelGetters(
        f,
        amgr.select(amgr.makeArray("ahoi", ARRAY_TYPE_INT_INT), imgr.makeNumber(55)),
        BigInteger.valueOf(123),
        "ahoi",
        true,
        ImmutableList.of(BigInteger.valueOf(55)));

    // The value for 'ahoi[66]' is not determined by the constraints from above,
    // because we only 'store' it in (a copy of) the array, but never read it.
    // Thus, the following test case depends on the solver and would be potentially wrong:
    //
    // testModelGetters(
    // f,
    // amgr.select(amgr.makeArray("ahoi", ARRAY_TYPE_INT_INT), imgr.makeNumber(66)),
    // BigInteger.valueOf(123),
    // "ahoi",
    // true);
  }

  @Test
  public void testGetArrays5c() throws SolverException, InterruptedException {
    requireParser();
    requireIntegers();
    requireArrays();
    requireArrayModel();

    // create formula for "arr[5:6]==[x,x] && x==123"
    BooleanFormula f =
        mgr.parse(
            """
            (declare-fun x () Int)
            (declare-fun arrgh () (Array Int Int))
            (declare-fun ahoi () (Array Int Int))
            (assert (and\
                (= (select (store arrgh 6 x) 5) x)\
                (= (select (store ahoi 6 x) 5) x)\
                (= x 123)\
            ))\
            """);

    testModelIterator(f);
    testModelGetters(f, imgr.makeVariable("x"), BigInteger.valueOf(123), "x");
    testModelGetters(
        f,
        amgr.select(amgr.makeArray("arrgh", ARRAY_TYPE_INT_INT), imgr.makeNumber(5)),
        BigInteger.valueOf(123),
        "arrgh",
        true,
        ImmutableList.of(BigInteger.valueOf(5)));
    testModelGetters(
        f,
        amgr.select(amgr.makeArray("ahoi", ARRAY_TYPE_INT_INT), imgr.makeNumber(5)),
        BigInteger.valueOf(123),
        "ahoi",
        true,
        ImmutableList.of(BigInteger.valueOf(5)));
  }

  @Test
  public void testGetArrays5d() throws SolverException, InterruptedException {
    requireParser();
    requireIntegers();
    requireArrays();
    requireArrayModel();

    // create formula for "arr[5:6]==[x,x] && x==123"
    BooleanFormula f =
        mgr.parse(
            """
            (declare-fun x () Int)
            (declare-fun arrgh () (Array Int Int))
            (declare-fun ahoi () (Array Int Int))
            (assert (and\
                (= (select (store arrgh 6 x) 5) x)\
                (= (select (store ahoi 6 x) 7) x)\
                (= x 123)\
            ))\
            """);

    testModelIterator(f);
    testModelGetters(f, imgr.makeVariable("x"), BigInteger.valueOf(123), "x");
    testModelGetters(
        f,
        amgr.select(amgr.makeArray("arrgh", ARRAY_TYPE_INT_INT), imgr.makeNumber(5)),
        BigInteger.valueOf(123),
        "arrgh",
        true,
        ImmutableList.of(BigInteger.valueOf(5)));
    testModelGetters(
        f,
        amgr.select(amgr.makeArray("ahoi", ARRAY_TYPE_INT_INT), imgr.makeNumber(7)),
        BigInteger.valueOf(123),
        "ahoi",
        true,
        ImmutableList.of(BigInteger.valueOf(7)));
  }

  @Test
  public void testGetArrays5e() throws SolverException, InterruptedException {
    requireParser();
    requireIntegers();
    requireArrays();
    requireArrayModel();

    // create formula for "arrgh[5:6]==[x,x] && ahoi[5,7] == [x,x] && x==123"
    BooleanFormula f =
        mgr.parse(
            """
            (declare-fun x () Int)
            (declare-fun arrgh () (Array Int Int))
            (declare-fun ahoi () (Array Int Int))
            (assert (and\
                (= (select (store arrgh 6 x) 5) x)\
                (= (select (store ahoi 7 x) 5) x)\
                (= x 123)\
            ))\
            """);

    testModelIterator(f);
    testModelGetters(f, imgr.makeVariable("x"), BigInteger.valueOf(123), "x");
    testModelGetters(
        f,
        amgr.select(amgr.makeArray("arrgh", ARRAY_TYPE_INT_INT), imgr.makeNumber(5)),
        BigInteger.valueOf(123),
        "arrgh",
        true,
        ImmutableList.of(BigInteger.valueOf(5)));
    testModelGetters(
        f,
        amgr.select(amgr.makeArray("ahoi", ARRAY_TYPE_INT_INT), imgr.makeNumber(5)),
        BigInteger.valueOf(123),
        "ahoi",
        true,
        ImmutableList.of(BigInteger.valueOf(5)));
  }

  @Test
  public void testGetArrays5f() throws SolverException, InterruptedException {
    requireParser();
    requireIntegers();
    requireArrays();
    requireArrayModel();

    // create formula for "arrgh[5:6]==[x,x] && ahoi[5,6] == [x,y] && y = 125 && x==123"
    BooleanFormula f =
        mgr.parse(
            """
            (declare-fun x () Int)
            (declare-fun y () Int)
            (declare-fun arrgh () (Array Int Int))
            (declare-fun ahoi () (Array Int Int))
            (assert (and\
                (= (select (store arrgh 6 x) 5) x)\
                (= (select (store ahoi 6 y) 5) x)\
                (= x 123)\
                (= y 125)\
            ))\
            """);

    testModelIterator(f);
    testModelGetters(f, imgr.makeVariable("x"), BigInteger.valueOf(123), "x");
    testModelGetters(
        f,
        amgr.select(amgr.makeArray("arrgh", ARRAY_TYPE_INT_INT), imgr.makeNumber(5)),
        BigInteger.valueOf(123),
        "arrgh",
        true,
        ImmutableList.of(BigInteger.valueOf(5)));
    testModelGetters(
        f,
        amgr.select(amgr.makeArray("ahoi", ARRAY_TYPE_INT_INT), imgr.makeNumber(5)),
        BigInteger.valueOf(123),
        "ahoi",
        true,
        ImmutableList.of(BigInteger.valueOf(5)));
  }

  @Test
  public void testGetArrays7() throws SolverException, InterruptedException {
    requireArrays();
    requireArrayModel();
    requireIntegers();

    ArrayFormula<IntegerFormula, IntegerFormula> array1 =
        amgr.makeArray("array", IntegerType, IntegerType);

    IntegerFormula selected = amgr.select(array1, imgr.makeNumber(1));
    BooleanFormula selectEq0 = imgr.equal(selected, imgr.makeNumber(0));
    // Note that store is not an assignment! This is just so that the implication fails and arr[1] =
    // 0
    BooleanFormula selectStore =
        imgr.equal(
            amgr.select(
                amgr.store(array1, imgr.makeNumber(1), imgr.makeNumber(7)), imgr.makeNumber(1)),
            imgr.makeNumber(0));

    BooleanFormula assert1 = bmgr.implication(bmgr.not(selectEq0), selectStore);

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(assert1);

      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        for (@SuppressWarnings("unused") ValueAssignment assignment : m) {
          // Check that we can iterate through with no crashes.
        }
        assertThat(m.evaluate(selected)).isEqualTo(BigInteger.ZERO);
      }
    }
  }

  @Test
  public void testGetArrays8() throws SolverException, InterruptedException {
    requireArrays();
    requireArrayModel();
    requireIntegers();

    ArrayFormula<IntegerFormula, IntegerFormula> array1 =
        amgr.makeArray("array", IntegerType, IntegerType);

    IntegerFormula selected = amgr.select(array1, imgr.makeNumber(1));
    BooleanFormula selectEq0 = imgr.equal(selected, imgr.makeNumber(0));
    IntegerFormula selectStore =
        amgr.select(amgr.store(array1, imgr.makeNumber(1), imgr.makeNumber(7)), imgr.makeNumber(1));
    // Note that store is not an assignment! This is just used to make the implication fail and
    // arr[1] =
    // 0
    BooleanFormula selectStoreEq0 = imgr.equal(selectStore, imgr.makeNumber(0));

    IntegerFormula arithEq7 =
        imgr.subtract(
            imgr.multiply(imgr.add(imgr.makeNumber(1), imgr.makeNumber(2)), imgr.makeNumber(3)),
            imgr.makeNumber(2));
    BooleanFormula selectStoreEq7 = imgr.equal(selectStore, arithEq7);

    // arr[1] = 0 -> (arr[1] = 7)[1] = 0
    // if the left is true, the right has to be, but its false => left false => overall TRUE
    BooleanFormula assert1 = bmgr.implication(selectEq0, selectStoreEq0);
    // arr[1] != 0 -> (arr[1] = 7)[1] = 7
    // left has to be true because of assert1 -> right has to be true as well
    BooleanFormula assert2 = bmgr.implication(bmgr.not(selectEq0), selectStoreEq7);

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(bmgr.and(assert1, assert2));

      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        for (@SuppressWarnings("unused") ValueAssignment assignment : m) {
          // Check that we can iterate through with no crashes.
        }
        assertThat(m.evaluate(selectStore)).isEqualTo(BigInteger.valueOf(7));
        assertThat(m.evaluate(arithEq7)).isEqualTo(BigInteger.valueOf(7));
        assertThat(m.evaluate(selected)).isNotEqualTo(BigInteger.valueOf(0));
      }
    }
  }

  @Test
  public void testGetArrays9() throws SolverException, InterruptedException {
    requireArrays();
    requireArrayModel();
    requireIntegers();

    ArrayFormula<IntegerFormula, IntegerFormula> array1 =
        amgr.makeArray("array1", IntegerType, IntegerType);

    ArrayFormula<IntegerFormula, IntegerFormula> array2 =
        amgr.makeArray("array2", IntegerType, IntegerType);

    IntegerFormula selected1 = amgr.select(array1, imgr.makeNumber(1));
    BooleanFormula selectEq0 = imgr.equal(selected1, imgr.makeNumber(0));
    BooleanFormula selectGT0 = imgr.greaterThan(selected1, imgr.makeNumber(0));
    BooleanFormula selectGTEmin1 = imgr.greaterOrEquals(selected1, imgr.makeNumber(-1));

    IntegerFormula selected2 = amgr.select(array2, imgr.makeNumber(1));
    BooleanFormula arr2LT0 = imgr.lessOrEquals(selected2, imgr.makeNumber(0));
    BooleanFormula select2GTEmin1 = imgr.greaterOrEquals(selected2, imgr.makeNumber(-1));

    // arr1[1] > 0 -> arr1[1] = 0
    // obviously false => arr[1] <= 0
    BooleanFormula assert1 = bmgr.implication(selectGT0, selectEq0);
    // arr1[1] > 0 -> arr2[1] <= 1
    // left holds because of the first assertion => arr2[1] <= 0
    BooleanFormula assert2 = bmgr.implication(bmgr.not(selectGT0), arr2LT0);
    // if now arr2[1] >= -1 -> arr1[1] >= -1
    // holds
    BooleanFormula assert3 = bmgr.implication(select2GTEmin1, selectGTEmin1);
    BooleanFormula assert4 = imgr.greaterThan(selected2, imgr.makeNumber(-2));
    // basicly just says that: -1 <= arr[1] <= 0 & -1 <= arr2[1] <= 0 up to this point
    // make the 2 array[1] values unequal
    BooleanFormula assert5 = bmgr.not(imgr.equal(selected1, selected2));

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(bmgr.and(assert1, assert2, assert3, assert4, assert5));

      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        for (@SuppressWarnings("unused") ValueAssignment assignment : m) {
          // Check that we can iterate through with no crashes.
        }
        if (m.evaluate(selected1).equals(BigInteger.valueOf(-1))) {
          assertThat(m.evaluate(selected1)).isEqualTo(BigInteger.valueOf(-1));
          assertThat(m.evaluate(selected2)).isEqualTo(BigInteger.valueOf(0));
        } else {
          assertThat(m.evaluate(selected1)).isEqualTo(BigInteger.valueOf(0));
          assertThat(m.evaluate(selected2)).isEqualTo(BigInteger.valueOf(-1));
        }
      }
    }
  }

  @Test
  public void testArrayWithManyValues() throws SolverException, InterruptedException {
    requireIntegers();
    requireArrays();
    requireArrayModel();

    // Let's store N values into an array and check that each one is in the model.
    // The example array formula is: for x in [1...N]: arr = store(arr, i_x, x)
    // as SMTLIB: arr = store(store(store(... store(array, 0, 0), 1, 1), ... , N-1, N-1)
    ArrayFormula<IntegerFormula, IntegerFormula> array =
        amgr.makeArray("array", IntegerType, IntegerType);
    ArrayFormula<IntegerFormula, IntegerFormula> storedArray = array;
    final int numValues = 100;
    for (int i = 0; i < numValues; i++) {
      storedArray = amgr.store(storedArray, imgr.makeNumber(i), imgr.makeNumber(i));
    }
    BooleanFormula query = amgr.equivalence(array, storedArray);

    List<ValueAssignment> assignments = testModelIterator(query);

    // Check that we only provide relevant assignments and ignore solver-internal variables.
    // Allow about 100 assignments plus small overhead, for arr[x] := x for 0 to 99.
    // Some solvers return additional assignments for constant array assignments.
    assertThat(assignments.size()).isIn(Range.closedOpen(99, 102));
  }

  @CanIgnoreReturnValue
  private ImmutableList<ValueAssignment> testModelIterator(BooleanFormula f)
      throws SolverException, InterruptedException {
    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(f);

      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        for (@SuppressWarnings("unused") ValueAssignment assignment : m) {
          // Check that we can iterate through with no crashes.
        }
        assertThat(prover.getModelAssignments()).containsExactlyElementsIn(m).inOrder();
        return m.asList();
      }
    }
  }

  private void testModelGetters(
      BooleanFormula constraint, Formula variable, Object expectedValue, String varName)
      throws SolverException, InterruptedException {
    testModelGetters(constraint, variable, expectedValue, varName, false);
  }

  private void testModelGetters(
      BooleanFormula constraint,
      Formula variable,
      Object expectedValue,
      String varName,
      boolean isArray)
      throws SolverException, InterruptedException {
    testModelGetters(constraint, variable, expectedValue, varName, isArray, ImmutableList.of());
  }

  /**
   * @param ufArgs use NULL to disable the argument check. Use NULL with care, whenever a
   *     nondeterministic result is expected, e.g., different assignments from different solvers!
   */
  private void testModelGetters(
      BooleanFormula constraint,
      Formula variable,
      Object expectedValue,
      String varName,
      boolean isArray,
      @Nullable List<Object> ufArgs)
      throws SolverException, InterruptedException {

    List<BooleanFormula> modelAssignments = new ArrayList<>();

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(constraint);
      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        assertThat(m.evaluate(variable)).isEqualTo(expectedValue);

        for (ValueAssignment va : m) {
          modelAssignments.add(va.getAssignmentAsFormula());
        }

        List<ValueAssignment> relevantAssignments =
            prover.getModelAssignments().stream()
                .filter(
                    assignment ->
                        assignment.getName().equals(varName)
                            && (ufArgs == null
                                || assignment.getArgumentsInterpretation().equals(ufArgs)))
                .toList();
        assert_()
            .withMessage(
                "No relevant assignment in model %s available for name '%s' with %s found.",
                prover.getModelAssignments(),
                varName,
                ufArgs == null ? "arbitrary parameters" : ("parameters " + ufArgs))
            .that(relevantAssignments)
            .isNotEmpty();

        if (isArray) {
          List<ValueAssignment> arrayAssignments =
              relevantAssignments.stream()
                  .filter(assignment -> expectedValue.equals(assignment.getValue()))
                  .toList();
          assertThat(arrayAssignments)
              .isNotEmpty(); // at least one assignment should have the wanted value

        } else {
          // normal variables have exactly one evaluation assigned to their name
          assertThat(relevantAssignments).hasSize(1);
          ValueAssignment assignment = Iterables.getOnlyElement(relevantAssignments);
          assertThat(assignment.getValue()).isEqualTo(expectedValue);
          assertThat(m.evaluate(assignment.getKey())).isEqualTo(expectedValue);
        }

        // before closing the model
        checkModelAssignmentsValid(constraint, modelAssignments);
      }

      // after closing the model, before closing the prover
      checkModelAssignmentsValid(constraint, modelAssignments);
    }

    // after closing the prover.
    checkModelAssignmentsValid(constraint, modelAssignments);
  }

  /**
   * This method checks two things: First, we check whether the model evaluation is implied by the
   * given constraint, i.e., whether this is a valid model. Second, we check whether all formulas
   * are still valid before/after closing the model and before/after closing the corresponding
   * prover.
   */
  private void checkModelAssignmentsValid(
      BooleanFormula constraint, List<BooleanFormula> pModelAssignments)
      throws SolverException, InterruptedException {
    // This can't work in Boolector with ufs as it always crashes with:
    // [btorslvfun] add_function_inequality_constraints: equality over non-array lambdas not
    // supported yet
    // TODO: only filter out UF formulas here, not all
    if (solver != Solvers.BOOLECTOR) {
      // CVC5 crashes here
      assertThatFormula(bmgr.and(pModelAssignments)).implies(constraint);
    }
  }

  @Test
  public void ufTest() throws SolverException, InterruptedException {
    requireQuantifiers();
    requireBitvectors();
    requireOptimization();

    BitvectorType t32 = FormulaType.getBitvectorTypeWithSize(32);
    FunctionDeclaration<BitvectorFormula> si1 = fmgr.declareUF("*signed_int@1", t32, t32);
    FunctionDeclaration<BitvectorFormula> si2 = fmgr.declareUF("*signed_int@2", t32, t32);
    BitvectorFormula ctr = bvmgr.makeVariable(t32, "*signed_int@1@counter");
    BitvectorFormula adr = bvmgr.makeVariable(t32, "__ADDRESS_OF_test");
    BitvectorFormula num0 = bvmgr.makeBitvector(32, 0);
    BitvectorFormula num4 = bvmgr.makeBitvector(32, 4);
    BitvectorFormula num10 = bvmgr.makeBitvector(32, 10);

    BooleanFormula a11 =
        bmgr.implication(
            bmgr.and(
                bvmgr.lessOrEquals(adr, ctr, false),
                bvmgr.lessThan(ctr, bvmgr.add(adr, num10), false)),
            bvmgr.equal(fmgr.callUF(si2, ctr), num0));
    BooleanFormula a21 =
        bmgr.not(
            bmgr.and(
                bvmgr.lessOrEquals(adr, ctr, false),
                bvmgr.lessThan(ctr, bvmgr.add(adr, num10), false)));
    BooleanFormula body =
        bmgr.and(
            a11, bmgr.implication(a21, bvmgr.equal(fmgr.callUF(si2, ctr), fmgr.callUF(si1, ctr))));
    BooleanFormula a1 = qmgr.forall(ctr, body);
    BooleanFormula a2 =
        bvmgr.equal(fmgr.callUF(si1, bvmgr.add(adr, bvmgr.multiply(num4, num0))), num0);

    BooleanFormula f = bmgr.and(a1, bvmgr.lessThan(num0, adr, true), bmgr.not(a2));

    checkModelIteration(f, true);
    checkModelIteration(f, false);
  }

  @SuppressWarnings("resource")
  private void checkModelIteration(BooleanFormula f, boolean useOptProver)
      throws SolverException, InterruptedException {
    ImmutableList<ValueAssignment> assignments;
    try (BasicProverEnvironment<?> prover =
        useOptProver
            ? context.newOptimizationProverEnvironment(ProverOptions.GENERATE_MODELS)
            : context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(f);
      assertThat(prover.isUnsat()).isFalse();
      try (Model m = prover.getModel()) {
        for (@SuppressWarnings("unused") ValueAssignment assignment : m) {
          // Check that we can iterate through with no crashes.
        }
        assertThat(prover.getModelAssignments()).containsExactlyElementsIn(m).inOrder();

        assignments = prover.getModelAssignments();
      }
    }

    assertThat(assignments.size())
        .isEqualTo(assignments.stream().map(ValueAssignment::getKey).distinct().count());

    List<BooleanFormula> assignmentFormulas = new ArrayList<>();
    for (ValueAssignment va : assignments) {
      assignmentFormulas.add(va.getAssignmentAsFormula());
      assertThatFormula(va.getAssignmentAsFormula())
          .isEqualTo(makeAssignment(va.getKey(), va.getValueAsFormula()));
      assertThat(
              ImmutableList.of(
                      Boolean.class,
                      BigInteger.class,
                      Rational.class,
                      Double.class,
                      FloatingPointNumber.class)
                  .stream()
                  .anyMatch(cls -> cls.isInstance(va.getValue())))
          .isTrue();
    }

    // Check that model is not contradicting
    assertThatFormula(bmgr.and(assignmentFormulas)).isSatisfiable();

    // Check that model does not contradict formula.
    // Check for implication is not possible, because formula "x=y" does not imply "{x=0,y=0}" and
    // formula "A = (store EMPTY x y)" is not implied by "{x=0,y=0,(select A 0)=0}" (EMPTY != A).
    assertThatFormula(bmgr.and(f, bmgr.and(assignmentFormulas))).isSatisfiable();
  }

  /**
   * Short-cut in cases where the type of the formula is unknown. Delegates to the corresponding
   * [boolean, integer, bitvector, ...] formula manager.
   */
  @SuppressWarnings("unchecked")
  private BooleanFormula makeAssignment(Formula pFormula1, Formula pFormula2) {
    FormulaType<?> pType = mgr.getFormulaType(pFormula1);
    assertWithMessage(
            "Trying to equalize two formulas %s and %s of different types %s and %s",
            pFormula1, pFormula2, pType, mgr.getFormulaType(pFormula2))
        .that(mgr.getFormulaType(pFormula1).equals(mgr.getFormulaType(pFormula2)))
        .isTrue();
    if (pType.isBooleanType()) {
      return bmgr.equivalence((BooleanFormula) pFormula1, (BooleanFormula) pFormula2);
    } else if (pType.isIntegerType()) {
      return imgr.equal((IntegerFormula) pFormula1, (IntegerFormula) pFormula2);
    } else if (pType.isRationalType()) {
      return rmgr.equal((RationalFormula) pFormula1, (RationalFormula) pFormula2);
    } else if (pType.isBitvectorType()) {
      return bvmgr.equal((BitvectorFormula) pFormula1, (BitvectorFormula) pFormula2);
    } else if (pType.isFloatingPointType()) {
      return fpmgr.assignment((FloatingPointFormula) pFormula1, (FloatingPointFormula) pFormula2);
    } else if (pType.isArrayType()) {
      @SuppressWarnings("rawtypes")
      ArrayFormula f2 = (ArrayFormula) pFormula2;
      return amgr.equivalence((ArrayFormula<?, ?>) pFormula1, f2);
    }
    throw new IllegalArgumentException(
        "Cannot make equality of formulas with type " + pType + " in the Solver!");
  }

  @Test
  public void quantifierTestShort() throws SolverException, InterruptedException {
    requireQuantifiers();
    requireIntegers();
    assume()
        .withMessage("Yices2 quantifier support is very limited at the moment")
        .that(solverToUse())
        .isNotEqualTo(Solvers.YICES2);

    IntegerFormula ctr = imgr.makeVariable("x");
    BooleanFormula body = imgr.equal(ctr, imgr.makeNumber(0));

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {

      // exists x : x==0
      prover.push(qmgr.exists(ctr, body));
      assertThat(prover.isUnsat()).isFalse();
      try (Model m = prover.getModel()) {
        for (ValueAssignment v : m) {
          // a value-assignment might have a different name, but the value should be "0".
          assertThat(BigInteger.ZERO.equals(v.getValue())).isTrue();
        }
      }
      prover.pop();

      // x==0
      prover.push(body);
      assertThat(prover.isUnsat()).isFalse();
      try (Model m = prover.getModel()) {
        ValueAssignment v = m.iterator().next();
        assertThat("x".equals(v.getName())).isTrue();
        assertThat(BigInteger.ZERO.equals(v.getValue())).isTrue();
      }
    }
  }

  private static final String SMALL_ARRAY_QUERY =
      "(declare-fun A1 () (Array Int Int))"
          + "(declare-fun A2 () (Array Int Int))"
          + "(declare-fun X () Int)"
          + "(declare-fun Y () Int)"
          + "(assert (= A1 (store A2 X Y)))";

  private static final String BIG_ARRAY_QUERY =
      "(declare-fun |V#2@| () Int)"
          + "(declare-fun z3name!115 () Int)"
          + "(declare-fun P42 () Bool)"
          + "(declare-fun M@3 () Int)"
          + "(declare-fun P43 () Bool)"
          + "(declare-fun |V#1@| () Int)"
          + "(declare-fun z3name!114 () Int)"
          + "(declare-fun P44 () Bool)"
          + "(declare-fun M@2 () Int)"
          + "(declare-fun P45 () Bool)"
          + "(declare-fun |It15@5| () Int)"
          + "(declare-fun |It13@5| () Int)"
          + "(declare-fun |H@12| () (Array Int Int))"
          + "(declare-fun |H@13| () (Array Int Int))"
          + "(declare-fun |It14@5| () Int)"
          + "(declare-fun |IN@5| () Int)"
          + "(declare-fun |It12@5| () Int)"
          + "(declare-fun |It11@5| () Int)"
          + "(declare-fun |It9@5| () Int)"
          + "(declare-fun |H@11| () (Array Int Int))"
          + "(declare-fun |It10@5| () Int)"
          + "(declare-fun |It8@5| () Int)"
          + "(declare-fun |Anew@3| () Int)"
          + "(declare-fun |Aprev@3| () Int)"
          + "(declare-fun |H@10| () (Array Int Int))"
          + "(declare-fun |At7@5| () Int)"
          + "(declare-fun |H@9| () (Array Int Int))"
          + "(declare-fun |At6@5| () Int)"
          + "(declare-fun |Anext@3| () Int)"
          + "(declare-fun |H@8| () (Array Int Int))"
          + "(declare-fun |At5@5| () Int)"
          + "(declare-fun |H@7| () (Array Int Int))"
          + "(declare-fun |At4@5| () Int)"
          + "(declare-fun |at3@5| () Int)"
          + "(declare-fun |ahead@3| () Int)"
          + "(declare-fun |anew@3| () Int)"
          + "(declare-fun gl@ () Int)"
          + "(declare-fun |It7@5| () Int)"
          + "(declare-fun |It6@5| () Int)"
          + "(declare-fun |It5@5| () Int)"
          + "(declare-fun |Ivalue@3| () Int)"
          + "(declare-fun i@2 () (Array Int Int))"
          + "(declare-fun i@3 () (Array Int Int))"
          + "(declare-fun P46 () Bool)"
          + "(declare-fun |It4@5| () Int)"
          + "(declare-fun |It4@3| () Int)"
          + "(declare-fun |IT@5| () Int)"
          + "(declare-fun |gl_read::T@4| () Int)"
          + "(declare-fun __VERIFIER_nondet_int@4 () Int)"
          + "(declare-fun |It15@3| () Int)"
          + "(declare-fun |It13@3| () Int)"
          + "(declare-fun |H@6| () (Array Int Int))"
          + "(declare-fun |It14@3| () Int)"
          + "(declare-fun |IN@3| () Int)"
          + "(declare-fun |It12@3| () Int)"
          + "(declare-fun |It11@3| () Int)"
          + "(declare-fun |It9@3| () Int)"
          + "(declare-fun |H@5| () (Array Int Int))"
          + "(declare-fun |It10@3| () Int)"
          + "(declare-fun |It8@3| () Int)"
          + "(declare-fun |Anew@2| () Int)"
          + "(declare-fun |Aprev@2| () Int)"
          + "(declare-fun |H@4| () (Array Int Int))"
          + "(declare-fun |At7@3| () Int)"
          + "(declare-fun |H@3| () (Array Int Int))"
          + "(declare-fun |At6@3| () Int)"
          + "(declare-fun |Anext@2| () Int)"
          + "(declare-fun |H@2| () (Array Int Int))"
          + "(declare-fun |At5@3| () Int)"
          + "(declare-fun |H@1| () (Array Int Int))"
          + "(declare-fun |At4@3| () Int)"
          + "(declare-fun |at3@3| () Int)"
          + "(declare-fun |ahead@2| () Int)"
          + "(declare-fun |anew@2| () Int)"
          + "(declare-fun |It7@3| () Int)"
          + "(declare-fun |It6@3| () Int)"
          + "(declare-fun |It5@3| () Int)"
          + "(declare-fun |Ivalue@2| () Int)"
          + "(declare-fun i@1 () (Array Int Int))"
          + "(declare-fun P47 () Bool)"
          + "(declare-fun |IT@3| () Int)"
          + "(declare-fun |gl_read::T@3| () Int)"
          + "(declare-fun __VERIFIER_nondet_int@2 () Int)"
          + "(assert "
          + "  (and (not (<= gl@ 0))"
          + "       (not (<= gl@ (- 64)))"
          + "       (= |gl_read::T@3| __VERIFIER_nondet_int@2)"
          + "       (= |Ivalue@2| |gl_read::T@3|)"
          + "       (= |It4@3| 20)"
          + "       (= |IT@3| z3name!114)"
          + "       (not (<= |V#1@| 0))"
          + "       (= |IN@3| |IT@3|)"
          + "       (not (<= |V#1@| (+ 64 gl@)))"
          + "       (not (<= |V#1@| (- 160)))"
          + "       (not (<= (+ |V#1@| (* 8 |It4@3|)) 0))"
          + "       (or (and P47 (not (<= |IN@3| 0))) (and (not P47) (not (>= |IN@3| 0))))"
          + "       (= i@2 (store i@1 |IN@3| |Ivalue@2|))"
          + "       (= |It5@3| |IN@3|)"
          + "       (= |It6@3| (+ 4 |It5@3|))"
          + "       (= |It7@3| |It6@3|)"
          + "       (= |anew@2| |It7@3|)"
          + "       (= |ahead@2| gl@)"
          + "       (= |at3@3| (select |H@1| |ahead@2|))"
          + "       (= |Anew@2| |anew@2|)"
          + "       (= |Aprev@2| |ahead@2|)"
          + "       (= |Anext@2| |at3@3|)"
          + "       (= |At4@3| |Anext@2|)"
          + "       (= |At5@3| (+ 4 |At4@3|))"
          + "       (= |H@2| (store |H@1| |At5@3| |Anew@2|))"
          + "       (= |H@3| (store |H@2| |Anew@2| |Anext@2|))"
          + "       (= |At6@3| |Anew@2|)"
          + "       (= |At7@3| (+ 4 |At6@3|))"
          + "       (= |H@4| (store |H@3| |At7@3| |Aprev@2|))"
          + "       (= |H@5| (store |H@4| |Aprev@2| |Anew@2|))"
          + "       (= |It8@3| |IN@3|)"
          + "       (= |It9@3| (+ 12 |It8@3|))"
          + "       (= |It10@3| |IN@3|)"
          + "       (= |It11@3| (+ 12 |It10@3|))"
          + "       (= |H@6| (store |H@5| |It9@3| |It11@3|))"
          + "       (= |It12@3| |IN@3|)"
          + "       (= |It13@3| (+ 12 |It12@3|))"
          + "       (= |It14@3| |IN@3|)"
          + "       (= |It15@3| (+ 12 |It14@3|))"
          + "       (= |H@7| (store |H@6| |It13@3| |It15@3|))"
          + "       (= |gl_read::T@4| __VERIFIER_nondet_int@4)"
          + "       (= |Ivalue@3| |gl_read::T@4|)"
          + "       (= |It4@5| 20)"
          + "       (= |IT@5| z3name!115)"
          + "       (not (<= |V#2@| 0))"
          + "       (= |IN@5| |IT@5|)"
          + "       (not (<= |V#2@| (+ |V#1@| (* 8 |It4@3|))))"
          + "       (not (<= |V#2@| (+ 160 |V#1@|)))"
          + "       (not (<= |V#2@| (- 160)))"
          + "       (not (<= (+ |V#2@| (* 8 |It4@5|)) 0))"
          + "       (or (and P46 (not (<= |IN@5| 0))) (and (not P46) (not (>= |IN@5| 0))))"
          + "       (= i@3 (store i@2 |IN@5| |Ivalue@3|))"
          + "       (= |It5@5| |IN@5|)"
          + "       (= |It6@5| (+ 4 |It5@5|))"
          + "       (= |It7@5| |It6@5|)"
          + "       (= |anew@3| |It7@5|)"
          + "       (= |ahead@3| gl@)"
          + "       (= |at3@5| (select |H@7| |ahead@3|))"
          + "       (= |Anew@3| |anew@3|)"
          + "       (= |Aprev@3| |ahead@3|)"
          + "       (= |Anext@3| |at3@5|)"
          + "       (= |At4@5| |Anext@3|)"
          + "       (= |At5@5| (+ 4 |At4@5|))"
          + "       (= |H@8| (store |H@7| |At5@5| |Anew@3|))"
          + "       (= |H@9| (store |H@8| |Anew@3| |Anext@3|))"
          + "       (= |At6@5| |Anew@3|)"
          + "       (= |At7@5| (+ 4 |At6@5|))"
          + "       (= |H@10| (store |H@9| |At7@5| |Aprev@3|))"
          + "       (= |H@11| (store |H@10| |Aprev@3| |Anew@3|))"
          + "       (= |It8@5| |IN@5|)"
          + "       (= |It9@5| (+ 12 |It8@5|))"
          + "       (= |It10@5| |IN@5|)"
          + "       (= |It11@5| (+ 12 |It10@5|))"
          + "       (= |H@12| (store |H@11| |It9@5| |It11@5|))"
          + "       (= |It12@5| |IN@5|)"
          + "       (= |It13@5| (+ 12 |It12@5|))"
          + "       (= |It14@5| |IN@5|)"
          + "       (= |It15@5| (+ 12 |It14@5|))"
          + "       (= |H@13| (store |H@12| |It13@5| |It15@5|))"
          + "       (or (and P45 (not (= M@2 0)))  (and (not P45) (= z3name!114 0)))"
          + "       (or (and P44 (= M@2 0)) (and (not P44) (= z3name!114 |V#1@|)))"
          + "       (or (and P43 (not (= M@3 0))) (and (not P43) (= z3name!115 0)))"
          + "       (or (and P42 (= M@3 0)) (and (not P42) (= z3name!115 |V#2@|)))))";

  private static final String MEDIUM_ARRAY_QUERY =
      "(declare-fun |H@1| () (Array Int Int))"
          + "(declare-fun |H@2| () (Array Int Int))"
          + "(declare-fun |H@3| () (Array Int Int))"
          + "(declare-fun |H@4| () (Array Int Int))"
          + "(declare-fun |H@5| () (Array Int Int))"
          + "(declare-fun |H@6| () (Array Int Int))"
          + "(declare-fun |H@7| () (Array Int Int))"
          + "(declare-fun |H@8| () (Array Int Int))"
          + "(declare-fun |H@9| () (Array Int Int))"
          + "(declare-fun |H@10| () (Array Int Int))"
          + "(declare-fun |H@11| () (Array Int Int))"
          + "(declare-fun |H@12| () (Array Int Int))"
          + "(declare-fun |H@13| () (Array Int Int))"
          + "(declare-fun I10 () Int)"
          + "(declare-fun I11 () Int)"
          + "(declare-fun I12 () Int)"
          + "(declare-fun I13 () Int)"
          + "(declare-fun I14 () Int)"
          + "(declare-fun I15 () Int)"
          + "(declare-fun |at3@5| () Int)"
          + "(declare-fun |at3@3| () Int)"
          + "(declare-fun |At5@3| () Int)"
          + "(declare-fun |At7@3| () Int)"
          + "(declare-fun |At7@5| () Int)"
          + "(declare-fun |ahead@3| () Int)"
          + "(declare-fun |ahead@2| () Int)"
          + "(declare-fun |At5@5| () Int)"
          + "(assert "
          + "  (and (not (<= |ahead@2| 0))"
          + "       (= |H@2| (store |H@1| |At5@3| 1))"
          + "       (= |H@3| (store |H@2| 3 1))"
          + "       (= |H@4| (store |H@3| 4 1))"
          + "       (= |H@5| (store |H@4| 5 1))"
          + "       (= |H@6| (store |H@5| 6 1))"
          + "       (= |H@7| (store |H@6| 7 1))"
          + "       (= |H@8| (store |H@7| 8 1))"
          + "       (= |at3@3| (select |H@1| |ahead@2|))"
          + "       (= |at3@5| (select |H@7| |ahead@3|))"
          + "       (= I11 (+ 12 I10))"
          + "       (= I13 (+ 12 I12))"
          + "       (= I15 (+ 12 I14))"
          + "       ))";

  private static final String UGLY_ARRAY_QUERY =
      "(declare-fun V () Int)"
          + "(declare-fun W () Int)"
          + "(declare-fun A () Int)"
          + "(declare-fun B () Int)"
          + "(declare-fun U () Int)"
          + "(declare-fun G () Int)"
          + "(declare-fun ARR () (Array Int Int))"
          + "(declare-fun EMPTY () (Array Int Int))"
          + "(assert "
          + "  (and (> (+ V U) 0)"
          + "       (not (= B (- 4)))"
          + "       (= ARR (store (store (store EMPTY G B) B G) A W))"
          + "       ))";

  private static final String UGLY_ARRAY_QUERY_2 =
      "(declare-fun A () Int)"
          + "(declare-fun B () Int)"
          + "(declare-fun ARR () (Array Int Int))"
          + "(declare-fun EMPTY () (Array Int Int))"
          + "(assert (and (= A 0) (= B 0) (= ARR (store (store EMPTY A 1) B 2))))";

  private static final String SMALL_BV_FLOAT_QUERY =
      "(declare-fun |f@2| () (_ FloatingPoint 8 23))"
          + "(declare-fun |p@3| () (_ BitVec 32))"
          + "(declare-fun *float@1 () (Array (_ BitVec 32) (_ FloatingPoint 8 23)))"
          + "(declare-fun |i@33| () (_ BitVec 32))"
          + "(declare-fun |Ai@| () (_ BitVec 32))"
          + "(declare-fun *unsigned_int@1 () (Array (_ BitVec 32) (_ BitVec 32)))"
          + "(assert (and (bvslt #x00000000 |Ai@|)"
          + "     (bvslt #x00000000 (bvadd |Ai@| #x00000020))"
          + "     (= |i@33| #x00000000)"
          + "     (= |p@3| |Ai@|)"
          + "     (= (select *unsigned_int@1 |Ai@|) |i@33|)"
          + "     (= |f@2| (select *float@1 |p@3|))"
          + "     (not (fp.eq ((_ to_fp 11 52) roundNearestTiesToEven |f@2|)"
          + "                 (_ +zero 11 52)))))";

  private static final String SMALL_BV_FLOAT_QUERY2 =
      "(declare-fun a () (_ FloatingPoint 8 23))"
          + "(declare-fun A () (Array (_ BitVec 32) (_ FloatingPoint 8 23)))"
          + "(assert (= a (select A #x00000000)))";

  @Test
  public void arrayTest1() throws SolverException, InterruptedException {
    requireParser();
    requireArrays();
    requireArrayModel();
    requireIntegers();

    for (String query :
        ImmutableList.of(
            SMALL_ARRAY_QUERY, MEDIUM_ARRAY_QUERY, UGLY_ARRAY_QUERY, UGLY_ARRAY_QUERY_2)) {
      BooleanFormula formula = context.getFormulaManager().parse(query);
      checkModelIteration(formula, false);
    }
  }

  @Test
  public void arrayTest2() throws SolverException, InterruptedException {
    requireParser();
    requireArrays();
    requireArrayModel();
    requireOptimization();
    requireIntegers();
    requireFloats();
    requireBitvectors();
    // only Z3 fulfills these requirements

    for (String query :
        ImmutableList.of(BIG_ARRAY_QUERY, SMALL_BV_FLOAT_QUERY, SMALL_BV_FLOAT_QUERY2)) {
      BooleanFormula formula = context.getFormulaManager().parse(query);
      checkModelIteration(formula, true);
      checkModelIteration(formula, false);
    }
  }

  private static final String ARRAY_QUERY_INT =
      "(declare-fun i () Int)"
          + "(declare-fun X () (Array Int Int))"
          + "(declare-fun Y () (Array Int Int))"
          + "(declare-fun Z () (Array Int Int))"
          + "(assert (and "
          + "  (= Y (store X i 0))"
          + "  (= (select Y 5) 1)"
          + "  (= Z (store Y 5 2))"
          + "))";

  private static final String ARRAY_QUERY_BV =
      "(declare-fun v () (_ BitVec 64))"
          + "(declare-fun A () (Array (_ BitVec 64) (_ BitVec 32)))"
          + "(declare-fun B () (Array (_ BitVec 64) (_ BitVec 32)))"
          + "(declare-fun C () (Array (_ BitVec 64) (_ BitVec 32)))"
          + "(assert (and "
          + "  (= B (store A v (_ bv0 32)))"
          + "  (= (select B (_ bv5 64)) (_ bv1 32))"
          + "  (= C (store B (_ bv5 64) (_ bv2 32)))"
          + "))";

  @Test
  public void arrayTest3() throws SolverException, InterruptedException {
    requireParser();
    requireIntegers();
    requireArrays();
    requireArrayModel();

    BooleanFormula formula = context.getFormulaManager().parse(ARRAY_QUERY_INT);
    checkModelIteration(formula, false);
  }

  @Test
  public void arrayTest4() throws SolverException, InterruptedException {
    requireParser();
    requireArrays();
    requireIntegers();
    requireBitvectors();

    BooleanFormula formula = context.getFormulaManager().parse(ARRAY_QUERY_BV);
    checkModelIteration(formula, false);
  }

  @Test
  public void arrayTest5()
      throws SolverException, InterruptedException, IllegalArgumentException, IOException {
    requireParser();
    requireArrays();
    requireBitvectors();

    BooleanFormula formula =
        context
            .getFormulaManager()
            .parse(
                Files.readString(Path.of("src/org/sosy_lab/java_smt/test/SMT2_UF_and_Array.smt2")));

    assume()
        .withMessage("Solver is quite slow for this example")
        .that(solverToUse())
        .isNoneOf(
            Solvers.CVC5,
            Solvers.MATHSAT5,
            Solvers.PRINCESS,
            Solvers.BITWUZLA,
            Solvers.SMTINTERPOL);

    checkModelIteration(formula, false);
  }

  /** Returns the arguments of an UF or array definition from the model. */
  private Iterable<Formula> getFunctionArgs(Formula pValue) {
    requireVisitor();
    return mgr.visit(
        pValue,
        new DefaultFormulaVisitor<>() {
          @Override
          protected Iterable<Formula> visitDefault(Formula f) {
            throw new IllegalArgumentException();
          }

          @Override
          public Iterable<Formula> visitFreeVariable(Formula f, String name) {
            // Base case for array values
            return ImmutableList.of();
          }

          @Override
          public Iterable<Formula> visitFunction(
              Formula f, List<Formula> args, FunctionDeclaration<?> functionDeclaration) {
            if (functionDeclaration.getKind().equals(FunctionDeclarationKind.SELECT)) {
              return FluentIterable.concat(
                  getFunctionArgs(args.get(0)), ImmutableList.of(args.get(1)));
            } else {
              // Assume its an UF value
              return args;
            }
          }
        });
  }

  /** Evaluate the UF or array constraint and check that the model contains the expected values. */
  private void checkModelContains(
      BooleanFormula pFormula, String pVar, Map<List<Formula>, Formula> expected) {
    requireArrayModel();

    try (var prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.addConstraint(pFormula);
      assertThat(prover.isUnsat()).isFalse();

      ImmutableMap.Builder<List<Formula>, Formula> builder = ImmutableMap.builder();
      try (var model = prover.getModel()) {
        for (var assignment : model.asList()) {
          if (assignment.getName().equals(pVar)) {
            builder.put(
                ImmutableList.copyOf(getFunctionArgs(assignment.getKey())),
                assignment.getValueAsFormula());
          }
        }
      }
      var model = builder.buildOrThrow();

      // Check that the model contains all expected assignments, except maybe one that may be
      // covered by the default value
      assertWithMessage(
              "Model assignments are different.\nActual model: %s\nExpected model: %s",
              model, expected)
          .that(Maps.difference(model, expected).entriesDiffering())
          .isEmpty();
      assertWithMessage(
              "Model assignments differ too much.\nActual model: %s\nExpected model: %s",
              model, expected)
          .that(Maps.difference(model, expected).entriesOnlyOnRight().size())
          .isLessThan(2);

    } catch (SolverException | InterruptedException e) {
      throw new RuntimeException(e);
    }
  }

  @Test
  public void testArray1Bv() {
    requireArrays();
    requireBitvectors();

    var bitvectorType = FormulaType.getBitvectorTypeWithSize(8);
    var array = amgr.makeArray("array", bitvectorType, bitvectorType);

    var idx = bvmgr.makeBitvector(8, 1);
    var val = bvmgr.makeBitvector(8, 10);

    checkModelContains(
        bvmgr.equal(amgr.select(array, idx), val),
        "array",
        ImmutableMap.of(ImmutableList.of(idx), val));
  }

  @Test
  public void testArray2Bv() {
    requireArrays();
    requireBitvectors();

    var bitvectorType = FormulaType.getBitvectorTypeWithSize(8);
    var array = amgr.makeArray("array", bitvectorType, bitvectorType);

    var idxA = bvmgr.makeBitvector(8, 1);
    var valA = bvmgr.makeBitvector(8, 10);

    var idxB = bvmgr.makeBitvector(8, 2);
    var valB = bvmgr.makeBitvector(8, 5);

    checkModelContains(
        bmgr.and(
            bvmgr.equal(amgr.select(array, idxA), valA),
            bvmgr.equal(amgr.select(array, idxB), valB)),
        "array",
        ImmutableMap.of(ImmutableList.of(idxA), valA, ImmutableList.of(idxB), valB));
  }

  @Test
  public void testArray1BvBV() {
    requireArrays();
    requireBitvectors();

    assume().that(solver).isNotEqualTo(Solvers.BOOLECTOR); // Doesn't support multiple indices

    var bitvectorType = FormulaType.getBitvectorTypeWithSize(8);
    var array =
        amgr.makeArray(
            "array", bitvectorType, FormulaType.getArrayType(bitvectorType, bitvectorType));

    var idxA = bvmgr.makeBitvector(8, 1);
    var idxB = bvmgr.makeBitvector(8, 7);
    var val = bvmgr.makeBitvector(8, 10);

    checkModelContains(
        bvmgr.equal(amgr.select(amgr.select(array, idxA), idxB), val),
        "array",
        ImmutableMap.of(ImmutableList.of(idxA, idxB), val));
  }

  @Test
  public void testArray2BvBv() {
    requireArrays();
    requireBitvectors();

    assume().that(solver).isNotEqualTo(Solvers.BOOLECTOR); // Doesn't support multiple indices

    // SmtInterpol returns the following model:
    // array[5,_]=20
    // array[3,2]=5    <- Only index without wildcards
    // array[3,_]=20
    // array[_,7]=10
    // array[_,_]=20
    assume().that(solver).isNotEqualTo(Solvers.SMTINTERPOL);

    // Test for 2d bitvector arrays with formula like:
    //     array[1][7] = 10  and  array[3][2] = 5  and  array[5][4] = 20
    // We have no default value, so the solver can choose any value for other indices,
    // and thus, we can miss one of the assignments in the model.
    var bitvectorType = FormulaType.getBitvectorTypeWithSize(8);
    var array =
        amgr.makeArray(
            "array", bitvectorType, FormulaType.getArrayType(bitvectorType, bitvectorType));

    var idxA1 = bvmgr.makeBitvector(8, 1);
    var idxA2 = bvmgr.makeBitvector(8, 7);
    var valA = bvmgr.makeBitvector(8, 10);

    var idxB1 = bvmgr.makeBitvector(8, 3);
    var idxB2 = bvmgr.makeBitvector(8, 2);
    var valB = bvmgr.makeBitvector(8, 5);

    var idxC1 = bvmgr.makeBitvector(8, 5);
    var idxC2 = bvmgr.makeBitvector(8, 4);
    var valC = bvmgr.makeBitvector(8, 20);

    checkModelContains(
        bmgr.and(
            bvmgr.equal(amgr.select(amgr.select(array, idxA1), idxA2), valA),
            bvmgr.equal(amgr.select(amgr.select(array, idxB1), idxB2), valB),
            bvmgr.equal(amgr.select(amgr.select(array, idxC1), idxC2), valC)),
        "array",
        ImmutableMap.of(
            ImmutableList.of(idxA1, idxA2), valA,
            ImmutableList.of(idxB1, idxB2), valB,
            ImmutableList.of(idxC1, idxC2), valC));
  }

  @Test
  public void testArrayStore1BvBvBv() {
    // Test for 3d bitvector arrays with exactly one element, and default value 0:
    //     array[1][7][21] = 11 && all other elements = 0,
    // modeled as:
    //     array = (Store (const ...) idxA (Store (const ..) idxB (Store (const ...) idx C val))
    requireArrays();
    requireBitvectors();

    assume().that(solver).isNotEqualTo(Solvers.BOOLECTOR); // Doesn't support multiple indices
    assume().that(solver).isNotEqualTo(Solvers.CVC4); // FIXME Broken in JavaSMT
    assume()
        .withMessage("Yices does not support constant arrays when mcsat is used")
        .that(solver)
        .isNotEqualTo(Solvers.YICES2);
    assume()
        .withMessage("SmtInterpol does not support constant arrays over bitvectors")
        .that(solverToUse())
        .isNotEqualTo(Solvers.SMTINTERPOL);

    var scalarType = FormulaType.getBitvectorTypeWithSize(8);

    var array1Type = FormulaType.getArrayType(scalarType, scalarType);
    var array2Type = FormulaType.getArrayType(scalarType, array1Type);
    var array3Type = FormulaType.getArrayType(scalarType, array2Type);

    var array = amgr.makeArray("array", array3Type.getIndexType(), array3Type.getElementType());

    var idxA = bvmgr.makeBitvector(scalarType.getSize(), 1);
    var idxB = bvmgr.makeBitvector(scalarType.getSize(), 7);
    var idxC1 = bvmgr.makeBitvector(scalarType.getSize(), 2);
    var val = bvmgr.makeBitvector(scalarType.getSize(), 1);

    // create empty 3d array, with default value 0
    var scalarConst = bvmgr.makeBitvector(scalarType.getSize(), 0);
    var array1Const = amgr.makeArray(array1Type, scalarConst);
    var array2Const = amgr.makeArray(array2Type, array1Const);
    var array3Const = amgr.makeArray(array3Type, array2Const);

    // store the value at the given indices
    var array1Value = amgr.store(array1Const, idxC1, val);
    var array2Value = amgr.store(array2Const, idxB, array1Value);
    var array3Value = amgr.store(array3Const, idxA, array2Value);

    checkModelContains(
        amgr.equivalence(array, array3Value),
        "array",
        ImmutableMap.of(ImmutableList.of(idxA, idxB, idxC1), val));
  }

  @Test
  public void testArrayStore2BvBvBv() {
    // Test for 3d bitvector arrays with exactly two elements, and default value 0:
    //     array[1][7][21] = 11 && array[1][7][22] = 12 && all other elements = 0
    // modeled as:
    //     array = (Store (const ...) idxA (Store (const ..) idxB (Store (const ...) idx C val))
    requireArrays();
    requireBitvectors();

    assume().that(solver).isNotEqualTo(Solvers.BOOLECTOR); // Doesn't support multiple indices
    assume()
        .withMessage("Yices does not support constant arrays when mcsat is used")
        .that(solver)
        .isNotEqualTo(Solvers.YICES2);
    assume()
        .withMessage("SmtInterpol does not support constant arrays over bitvectors")
        .that(solverToUse())
        .isNotEqualTo(Solvers.SMTINTERPOL);
    // FIXME CVC4 array model is sometimes broken in JavaSMT. Unfixable in CVC4, fixed in CVC5.
    assume().that(solver).isNotEqualTo(Solvers.CVC4);

    var scalarType = FormulaType.getBitvectorTypeWithSize(8);

    var array1Type = FormulaType.getArrayType(scalarType, scalarType);
    var array2Type = FormulaType.getArrayType(scalarType, array1Type);
    var array3Type = FormulaType.getArrayType(scalarType, array2Type);

    var array = amgr.makeArray("array", array3Type.getIndexType(), array3Type.getElementType());

    var idxA = bvmgr.makeBitvector(scalarType.getSize(), 1);
    var idxB = bvmgr.makeBitvector(scalarType.getSize(), 7);
    var idxC1 = bvmgr.makeBitvector(scalarType.getSize(), 21);
    var idxC2 = bvmgr.makeBitvector(scalarType.getSize(), 22);
    var val1 = bvmgr.makeBitvector(scalarType.getSize(), 11);
    var val2 = bvmgr.makeBitvector(scalarType.getSize(), 12);

    // create empty 3d array, with default value 0
    var scalarConst = bvmgr.makeBitvector(scalarType.getSize(), 0);
    var array1Const = amgr.makeArray(array1Type, scalarConst);
    var array2Const = amgr.makeArray(array2Type, array1Const);
    var array3Const = amgr.makeArray(array3Type, array2Const);

    // store the value at the given indices
    var array1Value = amgr.store(amgr.store(array1Const, idxC1, val1), idxC2, val2);
    var array2Value = amgr.store(array2Const, idxB, array1Value);
    var array3Value = amgr.store(array3Const, idxA, array2Value);

    checkModelContains(
        amgr.equivalence(array, array3Value),
        "array",
        ImmutableMap.of(
            ImmutableList.of(idxA, idxB, idxC1), val1, ImmutableList.of(idxA, idxB, idxC2), val2));
  }

  @Test
  public void testArray1Int() {
    requireArrays();
    requireArrayModel();
    requireIntegers();

    var array = amgr.makeArray("array", IntegerType, IntegerType);

    var idx = imgr.makeNumber(1);
    var val = imgr.makeNumber(10);

    checkModelContains(
        imgr.equal(amgr.select(array, idx), val),
        "array",
        ImmutableMap.of(ImmutableList.of(idx), val));
  }

  @Test
  public void testArray2Int() {
    requireArrays();
    requireArrayModel();
    requireIntegers();

    var array = amgr.makeArray("array", IntegerType, IntegerType);

    var idxA = imgr.makeNumber(1);
    var valA = imgr.makeNumber(10);

    var idxB = imgr.makeNumber(2);
    var valB = imgr.makeNumber(5);

    checkModelContains(
        bmgr.and(
            imgr.equal(amgr.select(array, idxA), valA), imgr.equal(amgr.select(array, idxB), valB)),
        "array",
        ImmutableMap.of(ImmutableList.of(idxA), valA, ImmutableList.of(idxB), valB));
  }

  @Test
  public void testArray1IntInt() {
    requireArrays();
    requireArrayModel();
    requireIntegers();

    var array =
        amgr.makeArray("array", IntegerType, FormulaType.getArrayType(IntegerType, IntegerType));

    var idxA = imgr.makeNumber(1);
    var idxB = imgr.makeNumber(7);
    var val = imgr.makeNumber(10);

    checkModelContains(
        imgr.equal(amgr.select(amgr.select(array, idxA), idxB), val),
        "array",
        ImmutableMap.of(ImmutableList.of(idxA, idxB), val));
  }

  @Test
  public void testArrayStore1IntIntInt() {
    // Test for 3d integer arrays with exactly one element
    // array = (Store (const ...) idxA (Store (const ..) idxB (Store (const ...) idx C val))
    requireArrays();
    requireIntegers();
    requireConstArrays();

    assume().that(solver).isNotEqualTo(Solvers.CVC4); // FIXME Broken in JavaSMT
    assume()
        .withMessage("Yices does not support constant arrays when mcsat is used")
        .that(solver)
        .isNotEqualTo(Solvers.YICES2);

    var scalarType = FormulaType.IntegerType;

    var array1Type = FormulaType.getArrayType(scalarType, scalarType);
    var array2Type = FormulaType.getArrayType(scalarType, array1Type);
    var array3Type = FormulaType.getArrayType(scalarType, array2Type);

    var array = amgr.makeArray("array", array3Type.getIndexType(), array3Type.getElementType());

    var idxA = imgr.makeNumber(1);
    var idxB = imgr.makeNumber(7);
    var idxC = imgr.makeNumber(2);
    var val = imgr.makeNumber(10);

    var scalarConst = imgr.makeNumber(0);
    var array1Const = amgr.makeArray(array1Type, scalarConst);
    var array2Const = amgr.makeArray(array2Type, array1Const);
    var array3Const = amgr.makeArray(array3Type, array2Const);

    var array1Value = amgr.store(array1Const, idxC, val);
    var array2Value = amgr.store(array2Const, idxB, array1Value);
    var array3Value = amgr.store(array3Const, idxA, array2Value);

    checkModelContains(
        amgr.equivalence(array, array3Value),
        "array",
        ImmutableMap.of(ImmutableList.of(idxA, idxB, idxC), val));
  }

  @Test
  public void testArray2IntInt() {
    requireArrays();
    requireArrayModel();
    requireIntegers();

    var array =
        amgr.makeArray("array", IntegerType, FormulaType.getArrayType(IntegerType, IntegerType));

    var idxA1 = imgr.makeNumber(1);
    var idxA2 = imgr.makeNumber(7);
    var valA = imgr.makeNumber(10);

    var idxB1 = imgr.makeNumber(3);
    var idxB2 = imgr.makeNumber(2);
    var valB = imgr.makeNumber(5);

    checkModelContains(
        bmgr.and(
            imgr.equal(amgr.select(amgr.select(array, idxA1), idxA2), valA),
            imgr.equal(amgr.select(amgr.select(array, idxB1), idxB2), valB)),
        "array",
        ImmutableMap.of(
            ImmutableList.of(idxA1, idxA2), valA, ImmutableList.of(idxB1, idxB2), valB));
  }

  @Test
  @SuppressWarnings("resource")
  public void multiCloseTest() throws SolverException, InterruptedException {
    Formula x;
    BooleanFormula eq;
    if (imgr != null) {
      x = imgr.makeVariable("x");
      eq = imgr.equal(imgr.makeVariable("x"), imgr.makeNumber(1));
    } else {
      // Boolector only has bitvectors
      x = bvmgr.makeVariable(8, "x");
      eq = bvmgr.equal(bvmgr.makeVariable(8, "x"), bvmgr.makeBitvector(8, 1));
    }
    ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS);
    try {
      prover.push(eq);
      assertThat(prover).isSatisfiable();
      Model m = prover.getModel();
      try {
        assertThat(m.evaluate(x)).isEqualTo(BigInteger.ONE);
        // close the model several times
      } finally {
        for (int i = 0; i < 10; i++) {
          m.close();
        }
      }
    } finally {
      // close the prover several times
      for (int i = 0; i < 10; i++) {
        prover.close();
      }
    }
  }

  @Test
  @SuppressWarnings("resource")
  public void modelAfterSolverCloseTest() throws SolverException, InterruptedException {
    ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS);
    if (imgr != null) {
      prover.push(imgr.equal(imgr.makeVariable("x"), imgr.makeNumber(1)));
    } else {
      prover.push(bvmgr.equal(bvmgr.makeVariable(8, "x"), bvmgr.makeBitvector(8, 1)));
    }
    assertThat(prover).isSatisfiable();
    Model m = prover.getModel();

    // close prover first
    prover.close();

    // try to access model, this should either fail fast or succeed
    try {
      if (imgr != null) {
        assertThat(m.evaluate(imgr.makeVariable("x"))).isEqualTo(BigInteger.ONE);
      } else {
        assertThat(m.evaluate(bvmgr.makeVariable(8, "x"))).isEqualTo(BigInteger.ONE);
      }
    } catch (IllegalStateException e) {
      // ignore
    } finally {
      m.close();
    }
  }

  @Test
  @SuppressWarnings("resource")
  public void delayedAccessToModelAfterAnotherAddConstraint()
      throws SolverException, InterruptedException {
    ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS);
    final BooleanFormula initialConstraint;
    if (imgr != null) {
      initialConstraint = imgr.equal(imgr.makeVariable("x"), imgr.makeVariable("y"));
    } else {
      initialConstraint = bvmgr.equal(bvmgr.makeVariable(8, "x"), bvmgr.makeVariable(8, "y"));
    }
    prover.push(initialConstraint); // PUSH x=y -> arbitrary model
    assertThat(prover).isSatisfiable();

    // get model for initial constraint
    Model m = prover.getModel();

    // change stack by pushing something else
    final BooleanFormula newConstraint;
    if (imgr != null) {
      newConstraint = imgr.equal(imgr.makeVariable("x"), imgr.makeNumber(5));
    } else {
      newConstraint = bvmgr.equal(bvmgr.makeVariable(8, "x"), bvmgr.makeBitvector(8, 5));
    }
    prover.addConstraint(newConstraint); // ADD x=5
    assertThat(prover).isSatisfiable();

    // try to access the previously generated model as explicit list
    final List<ValueAssignment> assignments = m.asList();
    assertThat(assignments).hasSize(2);
    System.out.println(assignments);
    if (imgr != null) {
      assertThat(
              assignments.stream()
                  .anyMatch(
                      a ->
                          a.getKey().equals(imgr.makeVariable("x"))
                              && a.getValue().equals(defaultValue)))
          .isTrue();
      assertThat(
              assignments.stream()
                  .anyMatch(
                      a ->
                          a.getKey().equals(imgr.makeVariable("y"))
                              && a.getValue().equals(defaultValue)))
          .isTrue();
    } else {
      assertThat(
              assignments.stream()
                  .anyMatch(
                      a ->
                          a.getKey().equals(bvmgr.makeVariable(8, "x"))
                              && a.getValue().equals(defaultValue)))
          .isTrue();
      assertThat(
              assignments.stream()
                  .anyMatch(
                      a ->
                          a.getKey().equals(bvmgr.makeVariable(8, "y"))
                              && a.getValue().equals(defaultValue)))
          .isTrue();
    }

    // try to access the previously generated model,
    // this should either fail fast or succeed with the old model (x=1)
    try {
      if (imgr != null) {
        assertThat(m.evaluate(imgr.makeVariable("x"))).isEqualTo(defaultValue);
      } else {
        assertThat(m.evaluate(bvmgr.makeVariable(8, "x"))).isEqualTo(defaultValue);
      }
      assertThat(solverToUse()).isIn(SOLVERS_WITH_PERSISTENT_MODEL);
    } catch (IllegalStateException e) {
      assertThat(solverToUse()).isNotIn(SOLVERS_WITH_PERSISTENT_MODEL);
    } finally {
      m.close();
    }
    prover.close();
  }

  @Test
  @SuppressWarnings("resource")
  public void delayedAccessToModelAfterAnotherPush() throws SolverException, InterruptedException {
    ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS);
    final BooleanFormula initialConstraint;
    if (imgr != null) {
      initialConstraint = imgr.equal(imgr.makeVariable("x"), imgr.makeVariable("y"));
    } else {
      initialConstraint = bvmgr.equal(bvmgr.makeVariable(8, "x"), bvmgr.makeVariable(8, "y"));
    }
    prover.push(initialConstraint); // PUSH x=y -> arbitrary model
    assertThat(prover).isSatisfiable();

    // get model for initial constraint
    Model m = prover.getModel();

    // change stack by pushing something else
    final BooleanFormula newConstraint;
    if (imgr != null) {
      newConstraint = imgr.equal(imgr.makeVariable("x"), imgr.makeNumber(5));
    } else {
      newConstraint = bvmgr.equal(bvmgr.makeVariable(8, "x"), bvmgr.makeBitvector(8, 5));
    }
    prover.push(newConstraint); // PUSH x=5
    assertThat(prover).isSatisfiable();

    // try to access the previously generated model as explicit list
    final List<ValueAssignment> assignments = m.asList();
    assertThat(assignments).hasSize(2);
    System.out.println(assignments);
    if (imgr != null) {
      assertThat(
              assignments.stream()
                  .anyMatch(
                      a ->
                          a.getKey().equals(imgr.makeVariable("x"))
                              && a.getValue().equals(defaultValue)))
          .isTrue();
      assertThat(
              assignments.stream()
                  .anyMatch(
                      a ->
                          a.getKey().equals(imgr.makeVariable("y"))
                              && a.getValue().equals(defaultValue)))
          .isTrue();
    } else {
      assertThat(
              assignments.stream()
                  .anyMatch(
                      a ->
                          a.getKey().equals(bvmgr.makeVariable(8, "x"))
                              && a.getValue().equals(defaultValue)))
          .isTrue();
      assertThat(
              assignments.stream()
                  .anyMatch(
                      a ->
                          a.getKey().equals(bvmgr.makeVariable(8, "y"))
                              && a.getValue().equals(defaultValue)))
          .isTrue();
    }

    // try to access the previously generated model,
    // this should either fail fast or succeed with the old model (x=1)
    try {
      if (imgr != null) {
        assertThat(m.evaluate(imgr.makeVariable("x"))).isEqualTo(defaultValue);
      } else {
        assertThat(m.evaluate(bvmgr.makeVariable(8, "x"))).isEqualTo(defaultValue);
      }
      assertThat(solverToUse()).isIn(SOLVERS_WITH_PERSISTENT_MODEL);
    } catch (IllegalStateException e) {
      assertThat(solverToUse()).isNotIn(SOLVERS_WITH_PERSISTENT_MODEL);
    } finally {
      m.close();
    }
    prover.close();
  }

  @Test
  @SuppressWarnings("resource")
  public void delayedAccessToModelAfterPop() throws SolverException, InterruptedException {
    ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS);
    final BooleanFormula initialConstraint;
    if (imgr != null) {
      initialConstraint = imgr.equal(imgr.makeVariable("x"), imgr.makeNumber(1));
    } else {
      initialConstraint = bvmgr.equal(bvmgr.makeVariable(8, "x"), bvmgr.makeBitvector(8, 1));
    }
    prover.push(initialConstraint); // PUSH x=1
    assertThat(prover).isSatisfiable();

    // get model for initial constraint
    Model m = prover.getModel();

    // change stack by pop
    prover.pop();
    assertThat(prover).isSatisfiable();

    // try to access the previously generated model as explicit list
    if (imgr != null) {
      assertThat(m.asList().get(0).getKey()).isEqualTo(imgr.makeVariable("x"));
      assertThat(m.asList().get(0).getValue()).isEqualTo(BigInteger.ONE);
    } else {
      assertThat(m.asList().get(0).getKey()).isEqualTo(bvmgr.makeVariable(8, "x"));
      assertThat(m.asList().get(0).getValue()).isEqualTo(BigInteger.ONE);
    }

    // try to access the previously generated model,
    // this should either fail fast or succeed with the old model (x=1)
    try {
      if (imgr != null) {
        assertThat(m.evaluate(imgr.makeVariable("x"))).isEqualTo(BigInteger.ONE);
      } else {
        assertThat(m.evaluate(bvmgr.makeVariable(8, "x"))).isEqualTo(BigInteger.ONE);
      }
      assertThat(solverToUse()).isIn(SOLVERS_WITH_PERSISTENT_MODEL);
    } catch (IllegalStateException e) {
      assertThat(solverToUse()).isNotIn(SOLVERS_WITH_PERSISTENT_MODEL);
    } finally {
      m.close();
    }
    prover.close();
  }

  @Test
  public void testGenerateModelsOption() throws SolverException, InterruptedException {
    try (ProverEnvironment prover = context.newProverEnvironment()) { // no option
      assertThat(prover).isSatisfiable();
      assertThrows(IllegalStateException.class, prover::getModel);
    }
  }

  @Test
  public void testGenerateModelsOption2() throws SolverException, InterruptedException {
    try (ProverEnvironment prover = context.newProverEnvironment()) { // no option
      assertThat(prover).isSatisfiable();
      assertThrows(IllegalStateException.class, prover::getModelAssignments);
    }
  }

  @Test
  public void testGetSmallIntegers1() throws SolverException, InterruptedException {
    requireIntegers();
    evaluateInModel(
        imgr.equal(imgr.makeVariable("x"), imgr.makeNumber(10)),
        imgr.add(imgr.makeVariable("x"), imgr.makeVariable("x")),
        BigInteger.valueOf(20));
  }

  @Test
  public void testGetSmallIntegers2() throws SolverException, InterruptedException {
    requireIntegers();
    evaluateInModel(
        imgr.equal(imgr.makeVariable("x"), imgr.makeNumber(10)),
        imgr.add(imgr.makeVariable("x"), imgr.makeNumber(1)),
        BigInteger.valueOf(11));
  }

  @Test
  public void testGetNegativeIntegers1() throws SolverException, InterruptedException {
    requireIntegers();
    evaluateInModel(
        imgr.equal(imgr.makeVariable("x"), imgr.makeNumber(-10)),
        imgr.add(imgr.makeVariable("x"), imgr.makeNumber(1)),
        BigInteger.valueOf(-9));
  }

  @Test
  public void testGetSmallIntegralRationals1() throws SolverException, InterruptedException {
    requireRationals();
    evaluateInModel(
        rmgr.equal(rmgr.makeVariable("x"), rmgr.makeNumber(1)),
        rmgr.add(rmgr.makeVariable("x"), rmgr.makeVariable("x")),
        BigInteger.valueOf(2));
  }

  @Test
  public void testGetRationals1() throws SolverException, InterruptedException {
    requireRationals();
    RationalFormula x = rmgr.makeVariable("x");
    evaluateInModel(
        rmgr.equal(x, rmgr.makeNumber(Rational.ofString("1/3"))), x, Rational.ofString("1/3"));
    evaluateInModel(
        rmgr.equal(x, rmgr.makeNumber(Rational.ofString("1/3"))),
        rmgr.multiply(x, rmgr.makeNumber(2)),
        Rational.ofString("2/3"));
    evaluateInModel(
        rmgr.equal(x, rmgr.makeNumber(Rational.ofString("1/3"))),
        rmgr.divide(x, rmgr.makeNumber(2)),
        Rational.ofString("1/6"));
  }

  @Test
  public void testGetBooleans1() throws SolverException, InterruptedException {
    evaluateInModel(bmgr.makeVariable("x"), bmgr.makeBoolean(true), true);
    evaluateInModel(bmgr.makeVariable("x"), bmgr.makeBoolean(false), false);
    evaluateInModel(
        bmgr.makeVariable("x"),
        bmgr.or(bmgr.makeVariable("x"), bmgr.not(bmgr.makeVariable("x"))),
        true);
    evaluateInModel(
        bmgr.makeVariable("x"),
        bmgr.and(bmgr.makeVariable("x"), bmgr.not(bmgr.makeVariable("x"))),
        false);
  }

  @Test // (timeout = 10_000)
  // TODO CVC5 crashes on making the first boolean symbol when using timeout ???.
  public void testDeeplyNestedFormulaLIA() throws SolverException, InterruptedException {
    requireIntegers();

    testDeeplyNestedFormula(
        depth -> imgr.makeVariable("i_" + depth),
        var -> imgr.equal(var, imgr.makeNumber(0)),
        var -> imgr.equal(var, imgr.makeNumber(1)));
  }

  @Test // (timeout = 10_000)
  // TODO CVC5 crashes on making the first boolean symbol when using timeout ???.
  public void testDeeplyNestedFormulaBV() throws SolverException, InterruptedException {
    requireBitvectors();

    testDeeplyNestedFormula(
        depth -> bvmgr.makeVariable(4, "bv_" + depth),
        var -> bvmgr.equal(var, bvmgr.makeBitvector(4, 0)),
        var -> bvmgr.equal(var, bvmgr.makeBitvector(4, 1)));
  }

  /**
   * Build a deep nesting that is easy to solve and can not be simplified by the solver. If any part
   * of JavaSMT or the solver tries to analyse all branches of this formula, the runtime is
   * exponential. We should avoid such a case.
   */
  private <T> void testDeeplyNestedFormula(
      Function<Integer, T> makeVar,
      Function<T, BooleanFormula> makeEqZero,
      Function<T, BooleanFormula> makeEqOne)
      throws SolverException, InterruptedException {
    // Warning: do never call "toString" on this formula!
    BooleanFormula f = bmgr.makeVariable("basis");

    // if every solver is fast enough, we could increase this number up to 100.
    int maxDepth = solverToUse() == Solvers.BITWUZLA ? 17 : 30;

    for (int depth = 0; depth < maxDepth; depth++) {
      T var = makeVar.apply(depth);
      f = bmgr.or(bmgr.and(f, makeEqZero.apply(var)), bmgr.and(f, makeEqOne.apply(var)));
    }

    // A depth of 16 results in 65.536 paths and model generation requires about 10-20 seconds if
    // badly implemented.
    // We expect the following model-generation to be 'fast', e.g., the (16 or more) variables
    // should be evaluated in an instant. If the time consumption is high, there is a bug or bad
    // performing implementation in JavaSMT.
    evaluateInModel(f, bmgr.makeVariable("basis"), true);
  }

  private void evaluateInModel(BooleanFormula constraint, Formula variable, Object expectedValue)
      throws SolverException, InterruptedException {

    try (ProverEnvironment prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(constraint);
      assertThat(prover).isSatisfiable();

      try (Model m = prover.getModel()) {
        assertThat(m.evaluate(variable)).isEqualTo(expectedValue);
      }
    }
  }
}
