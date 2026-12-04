// This file is part of JavaSMT,
// an API wrapper for a collection of SMT solvers:
// https://github.com/sosy-lab/java-smt
//
// SPDX-FileCopyrightText: 2024 Dirk Beyer <https://www.sosy-lab.org>
//
// SPDX-License-Identifier: Apache-2.0

package org.sosy_lab.java_smt.test;

import static com.google.common.truth.Truth.assertThat;
import static com.google.common.truth.Truth.assertWithMessage;
import static com.google.common.truth.TruthJUnit.assume;
import static org.sosy_lab.java_smt.api.FormulaType.getArrayType;

import com.google.common.base.Strings;
import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.Iterables;
import com.google.common.collect.Lists;
import com.google.common.truth.Truth;
import com.google.errorprone.annotations.CanIgnoreReturnValue;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Collection;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Map.Entry;
import java.util.Random;
import java.util.Set;
import java.util.stream.Stream;
import org.junit.Before;
import org.junit.Test;
import org.sosy_lab.common.rationals.Rational;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.ArrayFormula;
import org.sosy_lab.java_smt.api.BitvectorFormula;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.FloatingPointFormula;
import org.sosy_lab.java_smt.api.FloatingPointNumber;
import org.sosy_lab.java_smt.api.FloatingPointRoundingMode;
import org.sosy_lab.java_smt.api.Formula;
import org.sosy_lab.java_smt.api.FormulaManager;
import org.sosy_lab.java_smt.api.FormulaType;
import org.sosy_lab.java_smt.api.FormulaType.ArrayFormulaType;
import org.sosy_lab.java_smt.api.FormulaType.BitvectorType;
import org.sosy_lab.java_smt.api.FormulaType.FloatingPointType;
import org.sosy_lab.java_smt.api.FunctionDeclaration;
import org.sosy_lab.java_smt.api.FunctionDeclarationKind;
import org.sosy_lab.java_smt.api.NumeralFormula.IntegerFormula;
import org.sosy_lab.java_smt.api.QuantifiedFormulaManager.Quantifier;
import org.sosy_lab.java_smt.api.RegexFormula;
import org.sosy_lab.java_smt.api.SolverException;
import org.sosy_lab.java_smt.api.StringFormula;
import org.sosy_lab.java_smt.api.visitors.BooleanFormulaTransformationVisitor;
import org.sosy_lab.java_smt.api.visitors.BooleanFormulaVisitor;
import org.sosy_lab.java_smt.api.visitors.DefaultBooleanFormulaVisitor;
import org.sosy_lab.java_smt.api.visitors.DefaultFormulaVisitor;
import org.sosy_lab.java_smt.api.visitors.FormulaTransformationVisitor;
import org.sosy_lab.java_smt.api.visitors.FormulaVisitor;
import org.sosy_lab.java_smt.api.visitors.TraversalProcess;

public class SolverVisitorTest extends SolverBasedTest0.ParameterizedSolverBasedTest0 {

  /** visit a formula and fail on OTHER, i.e., unexpected function declaration type. */
  public static final class FunctionDeclarationVisitorNoOther
      extends DefaultFormulaVisitor<List<FunctionDeclarationKind>> {

    private final List<FunctionDeclarationKind> found = new ArrayList<>();
    private final FormulaManager manager;

    FunctionDeclarationVisitorNoOther(FormulaManager pMgr) {
      manager = pMgr;
    }

    @Override
    public List<FunctionDeclarationKind> visitFunction(
        Formula f, List<Formula> args, FunctionDeclaration<?> functionDeclaration) {
      found.add(functionDeclaration.getKind());
      Truth.assert_()
          .withMessage(
              "unexpected declaration kind '%s' in function '%s' with args '%s'.",
              functionDeclaration, f, args)
          .that(functionDeclaration.getKind())
          .isNotEqualTo(FunctionDeclarationKind.OTHER);
      for (Formula arg : args) {
        manager.visit(arg, this);
      }
      return visitDefault(f);
    }

    @Override
    protected List<FunctionDeclarationKind> visitDefault(Formula pF) {
      return found;
    }
  }

  /** visit a formula and fail on UF, i.e., uninterpreted function declaration type. */
  private final class FunctionDeclarationVisitorNoUF
      extends DefaultFormulaVisitor<List<FunctionDeclarationKind>> {

    private final List<FunctionDeclarationKind> found = new ArrayList<>();

    @Override
    public List<FunctionDeclarationKind> visitFunction(
        Formula f, List<Formula> args, FunctionDeclaration<?> functionDeclaration) {
      found.add(functionDeclaration.getKind());
      Truth.assert_()
          .withMessage(
              "uninterpreted function declaration '%s' in function '%s' with args '%s'.",
              functionDeclaration, f, args)
          .that(functionDeclaration.getKind())
          .isNotEqualTo(FunctionDeclarationKind.UF);
      for (Formula arg : args) {
        mgr.visit(arg, this);
      }
      return visitDefault(f);
    }

    @Override
    protected List<FunctionDeclarationKind> visitDefault(Formula pF) {
      return found;
    }
  }

  /** visit only constants and ignore other operations. */
  private final class ConstantsVisitor extends DefaultFormulaVisitor<List<Object>> {

    private final boolean recursive;
    private final List<Object> found = new ArrayList<>();

    ConstantsVisitor(boolean recursive) {
      this.recursive = recursive;
    }

    ConstantsVisitor() {
      this.recursive = false;
    }

    @Override
    public List<Object> visitConstant(Formula f, Object value) {
      found.add(value);
      return visitDefault(f);
    }

    @Override
    public List<Object> visitFunction(
        Formula f, List<Formula> args, FunctionDeclaration<?> functionDeclaration) {
      if (recursive) {
        for (Formula arg : args) {
          mgr.visit(arg, this);
        }
      }
      return visitDefault(f);
    }

    @Override
    protected List<Object> visitDefault(Formula pF) {
      return found;
    }
  }

  @Before
  public void setup() {
    requireVisitor();
  }

  @Test
  public void booleanIdVisit() {
    BooleanFormula t = bmgr.makeBoolean(true);
    BooleanFormula f = bmgr.makeBoolean(false);
    BooleanFormula x = bmgr.makeVariable("x");
    BooleanFormula y = bmgr.makeVariable("y");
    BooleanFormula z = bmgr.makeVariable("z");
    BooleanFormula and = bmgr.and(x, y);
    BooleanFormula or = bmgr.or(x, y);
    BooleanFormula ite = bmgr.ifThenElse(x, and, or);
    BooleanFormula impl = bmgr.implication(z, y);
    BooleanFormula eq = bmgr.equivalence(t, y);
    BooleanFormula not = bmgr.not(eq);

    for (BooleanFormula bf : ImmutableList.of(t, f, x, y, z, and, or, ite, impl, eq, not)) {
      BooleanFormulaVisitor<BooleanFormula> identityVisitor =
          new BooleanFormulaTransformationVisitor(mgr) {
            // we need a subclass, because the original class is 'abstract'
          };
      assertThatFormula(bmgr.visit(bf, identityVisitor)).isEqualTo(bf);
    }
  }

  @Test
  public void bitvectorIdVisit() throws SolverException, InterruptedException {
    requireBitvectors();
    BitvectorType bv8 = FormulaType.getBitvectorTypeWithSize(8);
    BitvectorFormula x = bvmgr.makeVariable(bv8, "x");
    BitvectorFormula y1 = bvmgr.makeVariable(bv8, "y");
    BitvectorFormula y2 = bvmgr.add(y1, bvmgr.makeBitvector(8, 13));
    BitvectorFormula y3 = bvmgr.makeBitvector(8, 13);

    for (BitvectorFormula y : new BitvectorFormula[] {y1, y2, y3}) {
      for (BooleanFormula f :
          ImmutableList.of(
              bvmgr.equal(x, y),
              bmgr.not(bvmgr.equal(x, y)),
              bvmgr.lessThan(x, y, true),
              bvmgr.lessThan(x, y, false),
              bvmgr.lessOrEquals(x, y, true),
              bvmgr.lessOrEquals(x, y, false),
              bvmgr.greaterThan(x, y, true),
              bvmgr.greaterThan(x, y, false),
              bvmgr.greaterOrEquals(x, y, true),
              bvmgr.greaterOrEquals(x, y, false))) {
        mgr.visit(f, new FunctionDeclarationVisitorNoUF());
        mgr.visit(f, new FunctionDeclarationVisitorNoOther(mgr));
        BooleanFormula f2 = mgr.transformRecursively(f, new FormulaTransformationVisitor(mgr) {});
        assertThat(f2).isEqualTo(f);
        assertThatFormula(f).isEquivalentTo(f2);
      }
      for (BitvectorFormula f :
          ImmutableList.of(
              bvmgr.add(x, y),
              bvmgr.subtract(x, y),
              bvmgr.multiply(x, y),
              bvmgr.and(x, y),
              bvmgr.or(x, y),
              bvmgr.xor(x, y),
              bvmgr.divide(x, y, true),
              bvmgr.divide(x, y, false),
              bvmgr.remainder(x, y, true),
              bvmgr.remainder(x, y, false),
              bvmgr.smodulo(x, y),
              bvmgr.not(x),
              bvmgr.negate(x),
              bvmgr.extract(x, 7, 5),
              bvmgr.extract(x, 7, 5),
              bvmgr.concat(x, y),
              bvmgr.rotateLeft(x, 1),
              bvmgr.rotateRight(x, 1),
              bvmgr.rotateLeft(x, y),
              bvmgr.rotateRight(x, y))) {
        mgr.visit(f, new FunctionDeclarationVisitorNoUF());
        mgr.visit(f, new FunctionDeclarationVisitorNoOther(mgr));
        BitvectorFormula f2 = mgr.transformRecursively(f, new FormulaTransformationVisitor(mgr) {});
        assertThat(f2).isEqualTo(f);
        assertThatFormula(bmgr.not(bvmgr.equal(f, f2))).isUnsatisfiable();
      }
    }
  }

  @Test
  public void bitvectorIdVisit2() throws SolverException, InterruptedException {
    requireBitvectors();
    BitvectorFormula n = bvmgr.makeBitvector(8, 13);

    for (BitvectorFormula f : new BitvectorFormula[] {n}) {
      mgr.visit(f, new SolverVisitorTest.FunctionDeclarationVisitorNoUF());
      mgr.visit(f, new SolverVisitorTest.FunctionDeclarationVisitorNoOther(mgr));
      BitvectorFormula f2 = mgr.transformRecursively(f, new FormulaTransformationVisitor(mgr) {});
      assertThat(f2).isEqualTo(f);
      assertThatFormula(bmgr.not(bvmgr.equal(f, f2))).isUnsatisfiable();
    }
  }

  @Test
  public void integerConstantVisit() {
    requireIntegers();
    for (long n :
        new long[] {
          0, 1, 2, 17, 127, 255, -1, -2, -17, -127, 127000, 255000, -100, -200, -1700, -127000,
          -255000,
        }) {
      SolverVisitorTest.ConstantsVisitor visitor = new ConstantsVisitor();
      mgr.visit(imgr.makeNumber(n), visitor);
      assertThat(visitor.found).containsExactly(BigInteger.valueOf(n));
    }
  }

  @Test
  public void rationalConstantVisit() {
    requireRationals();
    for (long n :
        new long[] {
          0, 1, 2, 17, 127, 255, -1, -2, -17, -127, 127000, 255000, -100, -200, -1700, -127000,
          -255000,
        }) {
      ConstantsVisitor visitor = new ConstantsVisitor();
      mgr.visit(rmgr.makeNumber(n), visitor); // normal integers as rationals
      assertThat(visitor.found).containsExactly(BigInteger.valueOf(n));
    }
    for (long n :
        new long[] {
          1, 2, 17, 127, 255, -1, -2, -17, -127, 127000, 255000, -100, -200, -1700, -127000,
          -255000,
        }) {
      ConstantsVisitor visitor = new ConstantsVisitor();
      mgr.visit(rmgr.makeNumber(Rational.ofLongs(n, 321)), visitor);
      assertThat(visitor.found).containsExactly(Rational.ofLongs(n, 321));
    }
  }

  @Test
  public void integerDivisionVisit() {
    requireIntegers();
    assume().that(solver).isNotEqualTo(Solvers.PRINCESS); // Princess will rewrite the term

    IntegerFormula x = imgr.makeVariable("x");
    IntegerFormula y = imgr.makeVariable("y");
    IntegerFormula c = imgr.makeNumber(7);

    if (solver.equals(Solvers.MATHSAT5)) {
      // MathSAT will rewrite if we don't use a variable in the denominator
      checkKind(imgr.divide(x, y), FunctionDeclarationKind.DIV);
    } else {
      // Otherwise, just use a constant to support solvers that don't have non-linear arithmetics
      checkKind(imgr.divide(x, c), FunctionDeclarationKind.DIV);
    }
  }

  @Test
  public void integerToBitvectorConversionVisit() {
    requireIntegers();
    requireBitvectors();

    // Yices does not support integer to bitvector conversions
    assume().that(solver).isNotEqualTo(Solvers.YICES2);
    // Princess uses mod_casts internally, which makes it hard to figure out when conversion happen
    // TODO Find out if mod_cast/int_cast could be mapped to (S)BV_TO_INT and INT_TO_BV
    assume().that(solver).isNotEqualTo(Solvers.PRINCESS);

    IntegerFormula x = imgr.makeVariable("x");
    checkKind(bvmgr.makeBitvector(8, x), FunctionDeclarationKind.INT_TO_BV);
  }

  @Test
  public void bitvectorToIntegerConversionVisit() {
    requireIntegers();
    requireBitvectors();

    // Yices does not support integer to bitvector conversions
    assume().that(solver).isNotEqualTo(Solvers.YICES2);
    // CVC4, CVC5 and Z3 will rewrite SBV_TO_INT to a term that only uses unsigned integers
    assume()
        .that(solver)
        .isNoneOf(Solvers.Z3, Solvers.Z3_WITH_INTERPOLATION, Solvers.CVC4, Solvers.CVC5);
    // Princess uses mod_casts internally, which makes it hard to figure out when conversion happen
    assume().that(solver).isNotEqualTo(Solvers.PRINCESS);

    BitvectorFormula y = bvmgr.makeVariable(8, "y");

    checkKind(bvmgr.toIntegerFormula(y, true), FunctionDeclarationKind.SBV_TO_INT);
    checkKind(bvmgr.toIntegerFormula(y, false), FunctionDeclarationKind.UBV_TO_INT);
  }

  @Test
  public void arrayVisit() {
    requireArrays();
    requireIntegers();

    ArrayFormulaType<IntegerFormula, IntegerFormula> arrayType =
        getArrayType(FormulaType.IntegerType, FormulaType.IntegerType);
    IntegerFormula index = imgr.makeNumber(1);
    IntegerFormula elem = imgr.makeNumber(123);

    ArrayFormula<IntegerFormula, IntegerFormula> arr = amgr.makeArray("some_array", arrayType);
    IntegerFormula selectedElem = amgr.select(arr, index);
    assertThat(mgr.visit(selectedElem, new FunctionDeclarationVisitorNoOther(mgr)))
        .containsExactly(FunctionDeclarationKind.SELECT);
    assertThat(mgr.visit(selectedElem, new ConstantsVisitor(true)))
        .containsExactly(BigInteger.valueOf(1));

    ArrayFormula<IntegerFormula, IntegerFormula> store = amgr.store(arr, index, elem);
    assertThat(mgr.visit(store, new FunctionDeclarationVisitorNoOther(mgr)))
        .containsExactly(FunctionDeclarationKind.STORE);
    assertThat(mgr.visit(store, new ConstantsVisitor(true)))
        .containsExactly(BigInteger.valueOf(1), BigInteger.valueOf(123));

    assume()
        .withMessage("Solver %s does not support initialization of arrays", solverToUse())
        .that(solverToUse())
        .isNotEqualTo(Solvers.OPENSMT);

    ArrayFormula<IntegerFormula, IntegerFormula> initializedArr = amgr.makeArray(arrayType, elem);
    assertThat(mgr.visit(initializedArr, new FunctionDeclarationVisitorNoOther(mgr)))
        .containsExactly(FunctionDeclarationKind.CONST);
    assertThat(mgr.visit(initializedArr, new ConstantsVisitor(true)))
        .containsExactly(BigInteger.valueOf(123));
  }

  @Test
  public void arrayVisitBitvector() {
    requireArrays();
    requireBitvectors();

    var arrayType =
        getArrayType(
            FormulaType.getBitvectorTypeWithSize(32), FormulaType.getBitvectorTypeWithSize(4));
    BitvectorFormula index = bvmgr.makeBitvector(32, 17);
    BitvectorFormula elem = bvmgr.makeBitvector(4, 2);

    var arr = amgr.makeArray("some_array", arrayType);
    BitvectorFormula selectedElem = amgr.select(arr, index);
    assertThat(mgr.visit(selectedElem, new FunctionDeclarationVisitorNoOther(mgr)))
        .containsExactly(FunctionDeclarationKind.SELECT);
    assertThat(mgr.visit(selectedElem, new ConstantsVisitor(true)))
        .containsExactly(BigInteger.valueOf(17));

    var store = amgr.store(arr, index, elem);
    assertThat(mgr.visit(store, new FunctionDeclarationVisitorNoOther(mgr)))
        .containsExactly(FunctionDeclarationKind.STORE);
    assertThat(mgr.visit(store, new ConstantsVisitor(true)))
        .containsExactly(BigInteger.valueOf(17), BigInteger.valueOf(2));

    assume()
        .withMessage("Solver %s does not support initialization of arrays", solverToUse())
        .that(solverToUse())
        .isNotEqualTo(Solvers.OPENSMT);

    var initializedArr = amgr.makeArray(arrayType, elem);
    assertThat(mgr.visit(initializedArr, new FunctionDeclarationVisitorNoOther(mgr)))
        .containsExactly(FunctionDeclarationKind.CONST);
    assertThat(mgr.visit(initializedArr, new ConstantsVisitor(true)))
        .containsExactly(BigInteger.valueOf(2));
  }

  @Test
  public void arrayTransform() throws SolverException, InterruptedException {
    requireArrays();
    requireIntegers();

    ArrayFormulaType<IntegerFormula, IntegerFormula> arrayType =
        getArrayType(FormulaType.IntegerType, FormulaType.IntegerType);
    IntegerFormula index = imgr.makeNumber(1);
    IntegerFormula elem = imgr.makeNumber(123);
    IntegerFormula x = imgr.makeVariable("some_var");

    ArrayFormula<IntegerFormula, IntegerFormula> arr = amgr.makeArray("some_array", arrayType);
    BooleanFormula f = imgr.equal(amgr.select(arr, index), x);
    BooleanFormula f2 = mgr.transformRecursively(f, new FormulaTransformationVisitor(mgr) {});
    assertThat(f2).isEqualTo(f);
    assertThatFormula(f).isEquivalentTo(f2);

    BooleanFormula f3 = amgr.equivalence(amgr.store(arr, index, elem), arr);
    BooleanFormula f4 = mgr.transformRecursively(f3, new FormulaTransformationVisitor(mgr) {});
    assertThat(f4).isEqualTo(f3);
    assertThatFormula(f3).isEquivalentTo(f4);

    assume()
        .withMessage("Solver %s does not support initialization of arrays", solverToUse())
        .that(solverToUse())
        .isNotEqualTo(Solvers.OPENSMT);

    BooleanFormula f5 = amgr.equivalence(amgr.makeArray(arrayType, elem), arr);
    BooleanFormula f6 = mgr.transformRecursively(f5, new FormulaTransformationVisitor(mgr) {});
    assertThat(f6).isEqualTo(f5);
    assertThatFormula(f5).isEquivalentTo(f6);
  }

  @Test
  public void bitvectorConstantVisit() {
    requireBitvectors();

    // check small bitsize
    for (long n : new long[] {0, 1, 2, 17, 99, 127, 255}) {
      ConstantsVisitor visitor = new ConstantsVisitor();
      mgr.visit(bvmgr.makeBitvector(8, n), visitor);
      assertThat(visitor.found).containsExactly(BigInteger.valueOf(n));
    }
    for (long n : new long[] {-1, -2, -17, -99, -127}) {
      ConstantsVisitor visitor = new ConstantsVisitor();
      mgr.visit(bvmgr.makeBitvector(8, n), visitor);
      assertThat(visitor.found)
          .containsExactly(BigInteger.ONE.shiftLeft(8).add(BigInteger.valueOf(n)));
    }

    // check normal bitsize
    for (long n : new long[] {0, 100, 200, 1700, 99000, 127000, 255000}) {
      ConstantsVisitor visitor = new ConstantsVisitor();
      mgr.visit(bvmgr.makeBitvector(32, n), visitor);
      assertThat(visitor.found).containsExactly(BigInteger.valueOf(n));
    }
    for (long n : new long[] {-100, -200, -1700, -99000, -127000, -255000}) {
      ConstantsVisitor visitor = new ConstantsVisitor();
      mgr.visit(bvmgr.makeBitvector(32, n), visitor);
      assertThat(visitor.found)
          .containsExactly(BigInteger.ONE.shiftLeft(32).add(BigInteger.valueOf(n)));
    }
  }

  @Test
  public void floatConstantVisit() {
    requireFloats();

    var testValues =
        ImmutableMap.<Double, String>builder()
            .put(Double.NEGATIVE_INFINITY, "1111110000000000")
            .put(-1d, "1011110000000000")
            .put(-2d, "1100000000000000")
            .put(0.0, "0000000000000000")
            .put(-0.0, "1000000000000000")
            .put(0.00001, "0000000010101000")
            .put(1d, "0011110000000000")
            .put(2d, "0100000000000000")
            .put(5.32, "0100010101010010")
            .put(10d, "0100100100000000")
            .put(Double.POSITIVE_INFINITY, "0111110000000000")
            .buildOrThrow();

    for (Entry<Double, String> entry : testValues.entrySet()) {
      checkFloatConstant(
          FormulaType.getDoublePrecisionFloatingPointType(),
          entry.getKey(),
          Strings.padStart(
              Long.toBinaryString(Double.doubleToRawLongBits(entry.getKey())), 64, '0'));
      checkFloatConstant(
          FormulaType.getSinglePrecisionFloatingPointType(),
          entry.getKey().floatValue(),
          Strings.padStart(
              Integer.toBinaryString(Float.floatToRawIntBits(entry.getKey().floatValue())),
              32,
              '0'));
      checkFloatConstant(
          FormulaType.getFloatingPointTypeFromSizesWithoutHiddenBit(5, 10),
          entry.getKey(),
          entry.getValue());
    }
  }

  private void checkFloatConstant(FloatingPointType prec, double value, String bits) {
    FloatingPointNumber fp = FloatingPointNumber.of(bits, prec);

    ConstantsVisitor visitor = new ConstantsVisitor();
    mgr.visit(fpmgr.makeNumber(value, prec), visitor);
    assertThat(visitor.found).containsExactly(fp);

    ConstantsVisitor visitor2 = new ConstantsVisitor();
    mgr.visit(
        fpmgr.makeNumber(fp.getExponent(), fp.getMantissa(), fp.getMathSign(), prec), visitor2);
    assertThat(visitor2.found).containsExactly(fp);
  }

  @Test
  public void floatIdVisit() {
    requireFloats();
    FloatingPointType fp = FormulaType.getSinglePrecisionFloatingPointType();
    FloatingPointFormula x = fpmgr.makeVariable("x", fp);
    FloatingPointFormula y = fpmgr.makeVariable("y", fp);

    for (Formula f :
        ImmutableList.of(
            fpmgr.equalWithFPSemantics(x, y),
            fpmgr.add(x, y),
            fpmgr.subtract(x, y),
            fpmgr.multiply(x, y),
            fpmgr.lessThan(x, y),
            fpmgr.lessOrEquals(x, y),
            fpmgr.greaterThan(x, y),
            fpmgr.greaterOrEquals(x, y),
            fpmgr.divide(x, y),
            fpmgr.round(x, FloatingPointRoundingMode.NEAREST_TIES_TO_EVEN),
            // fpmgr.round(x, FloatingPointRoundingMode.NEAREST_TIES_AWAY),
            fpmgr.round(x, FloatingPointRoundingMode.TOWARD_POSITIVE),
            fpmgr.round(x, FloatingPointRoundingMode.TOWARD_NEGATIVE),
            fpmgr.round(x, FloatingPointRoundingMode.TOWARD_ZERO))) {
      mgr.visit(f, new FunctionDeclarationVisitorNoOther(mgr));
      mgr.visit(f, new FunctionDeclarationVisitorNoUF());
      Formula f2 = mgr.transformRecursively(f, new FormulaTransformationVisitor(mgr) {});
      assertThat(f2).isEqualTo(f);
    }
  }

  @Test
  public void floatMoreVisit() {
    requireFloats();
    requireBitvectors();
    FloatingPointType fp = FormulaType.getSinglePrecisionFloatingPointType();
    FloatingPointFormula x = fpmgr.makeVariable("x", fp);
    FloatingPointFormula y = fpmgr.makeVariable("x", fp);
    BitvectorFormula z = bvmgr.makeVariable(32, "z");

    checkKind(
        fpmgr.castTo(x, true, FormulaType.getBitvectorTypeWithSize(32)),
        FunctionDeclarationKind.FP_CASTTO_SBV);
    checkKind(
        fpmgr.castTo(x, true, FormulaType.getDoublePrecisionFloatingPointType()),
        FunctionDeclarationKind.FP_CASTTO_FP);
    checkKind(
        fpmgr.castTo(x, false, FormulaType.getBitvectorTypeWithSize(32)),
        FunctionDeclarationKind.FP_CASTTO_UBV);
    checkKind(
        fpmgr.castTo(x, false, FormulaType.getDoublePrecisionFloatingPointType()),
        FunctionDeclarationKind.FP_CASTTO_FP);
    checkKind(fpmgr.isNaN(x), FunctionDeclarationKind.FP_IS_NAN);
    checkKind(fpmgr.isNegative(x), FunctionDeclarationKind.FP_IS_NEGATIVE);
    checkKind(fpmgr.isInfinity(x), FunctionDeclarationKind.FP_IS_INF);
    checkKind(fpmgr.isNormal(x), FunctionDeclarationKind.FP_IS_NORMAL);
    checkKind(fpmgr.isSubnormal(x), FunctionDeclarationKind.FP_IS_SUBNORMAL);
    checkKind(fpmgr.isZero(x), FunctionDeclarationKind.FP_IS_ZERO);
    checkKind(fpmgr.abs(x), FunctionDeclarationKind.FP_ABS);
    checkKind(fpmgr.max(x, y), FunctionDeclarationKind.FP_MAX);
    checkKind(fpmgr.min(x, y), FunctionDeclarationKind.FP_MIN);
    checkKind(fpmgr.sqrt(x), FunctionDeclarationKind.FP_SQRT);
    if (!ImmutableList.of(Solvers.CVC4, Solvers.CVC5, Solvers.BITWUZLA)
        .contains(solverToUse())) { // CVC4/CVC5 and bitwuzla do not support this operation
      // On Bitwuzla we replaces "fp_to_bv(fpTerm)" with "newVar" and the adds the assertion
      // "fpTerm = bv_to_fp(newVar)" as a side condition. Unfortunately this workaround will not
      // work for this test.
      checkKind(fpmgr.toIeeeBitvector(x), FunctionDeclarationKind.FP_AS_IEEEBV);
    }
    checkKind(
        fpmgr.castFrom(z, true, FormulaType.getSinglePrecisionFloatingPointType()),
        FunctionDeclarationKind.BV_SCASTTO_FP);
    checkKind(
        fpmgr.castFrom(z, false, FormulaType.getSinglePrecisionFloatingPointType()),
        FunctionDeclarationKind.BV_UCASTTO_FP);
  }

  @Test
  public void fpToBvTest() {
    requireFloats();
    requireBitvectors();
    requireFPToBitvector();

    var fpType = FormulaType.getFloatingPointTypeFromSizesWithoutHiddenBit(5, 10);
    var visitor =
        new DefaultFormulaVisitor<Void>() {
          @Override
          protected Void visitDefault(Formula f) {
            return null;
          }
        };

    for (int num : ImmutableList.of(0, 1, 4, 16, 256, 1024)) {
      Formula bv2fp = fpmgr.fromIeeeBitvector(bvmgr.makeBitvector(16, num), fpType);
      mgr.visit(bv2fp, visitor);
      Formula fp2bv = fpmgr.toIeeeBitvector(fpmgr.makeNumber(num, fpType));
      mgr.visit(fp2bv, visitor);
    }
  }

  @Test
  public void bvVisit() throws SolverException, InterruptedException {
    requireBitvectors();
    BitvectorFormula x = bvmgr.makeVariable(5, "x");

    for (BitvectorFormula f :
        ImmutableList.of(bvmgr.extend(x, 10, true), bvmgr.extend(x, 10, false))) {
      BitvectorFormula f2 = mgr.transformRecursively(f, new FormulaTransformationVisitor(mgr) {});
      assertThat(f2).isEqualTo(f);
      assertThatFormula(bmgr.not(bvmgr.equal(f, f2))).isUnsatisfiable();
    }
  }

  @Test
  public void bvVisitFunctionArgs() {
    requireBitvectors();
    BitvectorFormula x = bvmgr.makeVariable(5, "x");
    BitvectorFormula y = bvmgr.makeVariable(5, "y");

    final List<Formula> formulas =
        Lists.newArrayList(
            bvmgr.lessOrEquals(x, y, true),
            bvmgr.lessOrEquals(x, y, false),
            bvmgr.lessThan(x, y, true),
            bvmgr.lessThan(x, y, false),
            bvmgr.greaterOrEquals(x, y, true),
            bvmgr.greaterOrEquals(x, y, false),
            bvmgr.greaterThan(x, y, true),
            bvmgr.greaterThan(x, y, false),
            bvmgr.add(x, y),
            bvmgr.subtract(x, y),
            bvmgr.multiply(x, y),
            bvmgr.divide(x, y, true),
            bvmgr.divide(x, y, false),
            bvmgr.remainder(x, y, true),
            bvmgr.remainder(x, y, false),
            bvmgr.and(x, y),
            bvmgr.or(x, y),
            bvmgr.xor(x, y),
            bvmgr.equal(x, y),
            bvmgr.not(x),
            bvmgr.negate(y));
    if (Solvers.MATHSAT5 != solver) {
      formulas.add(bvmgr.smodulo(x, y));
    }

    for (Formula f : formulas) {
      mgr.visitRecursively(
          f,
          new DefaultFormulaVisitor<>() {

            @Override
            protected TraversalProcess visitDefault(Formula pF) {
              return TraversalProcess.CONTINUE;
            }

            @Override
            public TraversalProcess visitFunction(
                Formula pF, List<Formula> pArgs, FunctionDeclaration<?> pDeclaration) {
              switch (pDeclaration.getKind()) {
                case NOT, BV_NOT, BV_NEG -> assertThat(pArgs).hasSize(1);
                case ITE -> assertThat(pArgs).hasSize(3);
                case EQ, BV_SLT, BV_SLE, BV_SGT, BV_SGE, BV_ULT, BV_ULE, BV_UGT, BV_UGE ->
                    assertThat(pArgs).hasSize(2);
                case BV_ADD -> {
                  assertThat(pArgs).contains(x);
                  assertThat(pArgs).hasSize(2);
                }
                case BV_MUL -> {
                  assertThat(pArgs).contains(y);
                  assertThat(pArgs).hasSize(2);
                  // Yices is special in some cases
                  if (Solvers.YICES2 != solverToUse()) {
                    assertThat(pArgs).contains(x);
                  }
                }
                default -> {
                  if (Solvers.YICES2 != solverToUse()) {
                    assertThat(pArgs).hasSize(2);
                    assertThat(pArgs).containsExactly(x, y);
                  }
                }
              }
              return visitDefault(pF);
            }
          });
    }
  }

  @Test
  public void stringInBooleanFormulaIdVisit() throws SolverException, InterruptedException {
    requireStrings();
    assume()
        .withMessage("Solver %s does not support the complete theory of strings", solverToUse())
        .that(solverToUse())
        .isNotEqualTo(Solvers.Z3_WITH_INTERPOLATION);

    StringFormula x = smgr.makeVariable("xVariable");
    StringFormula y = smgr.makeVariable("yVariable");
    RegexFormula r = smgr.makeRegex("regex1");

    for (BooleanFormula f :
        ImmutableList.of(
            smgr.equal(x, y),
            smgr.contains(x, y),
            smgr.lessThan(x, y),
            smgr.lessOrEquals(x, y),
            smgr.greaterOrEquals(x, y),
            smgr.greaterThan(x, y),
            smgr.prefix(x, y),
            smgr.suffix(x, y),
            smgr.in(x, r))) {
      mgr.visit(f, new SolverVisitorTest.FunctionDeclarationVisitorNoUF());
      mgr.visit(f, new SolverVisitorTest.FunctionDeclarationVisitorNoOther(mgr));
      BooleanFormula f2 = mgr.transformRecursively(f, new FormulaTransformationVisitor(mgr) {});
      assertThat(f2).isEqualTo(f);
      assertThatFormula(f).isEquivalentTo(f2);
    }
  }

  @Test
  public void stringInStringFormulaVisit() throws SolverException, InterruptedException {
    requireStrings();
    assume()
        .withMessage("Solver %s does not support the complete theory of strings", solverToUse())
        .that(solverToUse())
        .isNotEqualTo(Solvers.Z3_WITH_INTERPOLATION);

    StringFormula x = smgr.makeVariable("xVariable");
    StringFormula y = smgr.makeVariable("yVariable");
    StringFormula z = smgr.makeString("zAsString");
    IntegerFormula offset = imgr.makeVariable("offset");
    IntegerFormula len = imgr.makeVariable("len");
    IntegerFormula cp = imgr.makeVariable("cp");

    ImmutableList.Builder<StringFormula> formulas =
        ImmutableList.<StringFormula>builder()
            .add(smgr.substring(x, offset, len))
            .add(smgr.replace(x, y, z))
            .add(smgr.charAt(x, offset))
            .add(smgr.toStringFormula(offset))
            .add(smgr.concat(x, y, z));
    if (solverToUse() != Solvers.PRINCESS) {
      // TODO Princess crashes with MatchError of IFunApp, fixed in Ostrich 2.0
      formulas.add(smgr.fromCodePoint(cp));
    }
    if (solverToUse() != Solvers.Z3) {
      formulas.add(smgr.replaceAll(x, y, z)); // unsupported in Z3
    }
    for (StringFormula f : formulas.build()) {
      mgr.visit(f, new FunctionDeclarationVisitorNoUF());
      mgr.visit(f, new FunctionDeclarationVisitorNoOther(mgr));
      StringFormula f2 = mgr.transformRecursively(f, new FormulaTransformationVisitor(mgr) {});
      assertThat(f2).isEqualTo(f);
      assertThatFormula(bmgr.not(smgr.equal(f, f2))).isUnsatisfiable();
    }
    {
      IntegerFormula f = smgr.toCodePoint(y);
      mgr.visit(f, new FunctionDeclarationVisitorNoUF());
      mgr.visit(f, new FunctionDeclarationVisitorNoOther(mgr));
      IntegerFormula f2 = mgr.transformRecursively(f, new FormulaTransformationVisitor(mgr) {});
      assertThat(f2).isEqualTo(f);
      assertThatFormula(bmgr.not(imgr.equal(f, f2))).isUnsatisfiable();
    }
  }

  @Test
  public void stringInRegexFormulaVisit() {
    requireStrings();
    assume()
        .withMessage("Solver %s does not support the complete theory of strings", solverToUse())
        .that(solverToUse())
        .isNotEqualTo(Solvers.Z3_WITH_INTERPOLATION);

    RegexFormula r = smgr.makeRegex("regex1");
    RegexFormula s = smgr.makeRegex("regex2");

    ImmutableList.Builder<RegexFormula> formulas =
        ImmutableList.<RegexFormula>builder()
            .add(smgr.union(r, s))
            .add(smgr.closure(r))
            .add(smgr.concat(r, r, r, s, s, s))
            .add(smgr.cross(r));
    formulas.add(smgr.difference(r, s)).add(smgr.complement(r));
    for (RegexFormula f : formulas.build()) {
      mgr.visit(f, new SolverVisitorTest.FunctionDeclarationVisitorNoUF());
      mgr.visit(f, new SolverVisitorTest.FunctionDeclarationVisitorNoOther(mgr));
      RegexFormula f2 = mgr.transformRecursively(f, new FormulaTransformationVisitor(mgr) {});
      assertThat(f2).isEqualTo(f);
    }
  }

  @Test
  public void stringInIntegerFormulaVisit() throws SolverException, InterruptedException {
    requireStrings();
    assume()
        .withMessage("Solver %s does not support the complete theory of strings", solverToUse())
        .that(solverToUse())
        .isNotEqualTo(Solvers.Z3_WITH_INTERPOLATION);

    StringFormula x = smgr.makeVariable("xVariable");
    StringFormula y = smgr.makeVariable("yVariable");
    IntegerFormula offset = imgr.makeVariable("offset");

    for (IntegerFormula f :
        ImmutableList.of(smgr.indexOf(x, y, offset), smgr.length(x), smgr.toIntegerFormula(x))) {
      mgr.visit(f, new FunctionDeclarationVisitorNoUF());
      mgr.visit(f, new FunctionDeclarationVisitorNoOther(mgr));
      IntegerFormula f2 = mgr.transformRecursively(f, new FormulaTransformationVisitor(mgr) {});
      assertThat(f2).isEqualTo(f);
      assertThatFormula(bmgr.not(imgr.equal(f, f2))).isUnsatisfiable();
    }
  }

  private void checkKind(Formula f, FunctionDeclarationKind expected) {
    FunctionDeclarationVisitorNoOther visitor = new FunctionDeclarationVisitorNoOther(mgr);
    mgr.visit(f, visitor);
    Truth.assert_()
        .withMessage(
            "declaration kind '%s' in function '%s' not available, only found '%s'.",
            expected, f, visitor.found)
        .that(visitor.found)
        .contains(expected);
  }

  @Test
  public void booleanIdVisitWithAtoms() {
    requireIntegers();
    IntegerFormula n12 = imgr.makeNumber(12);
    IntegerFormula a = imgr.makeVariable("a");
    IntegerFormula b = imgr.makeVariable("b");
    IntegerFormula sum = imgr.add(a, b);
    IntegerFormula diff = imgr.subtract(a, b);
    IntegerFormula neg = imgr.negate(a);
    BooleanFormula eq = imgr.equal(n12, a);
    IntegerFormula ite = bmgr.ifThenElse(eq, sum, diff);

    for (IntegerFormula f : ImmutableList.of(a, b, n12, neg, ite)) {
      BooleanFormulaVisitor<BooleanFormula> identityVisitor =
          new BooleanFormulaTransformationVisitor(mgr) {};
      BooleanFormula bf = imgr.equal(n12, f);
      assertThatFormula(bmgr.visit(bf, identityVisitor)).isEqualTo(bf);
    }
  }

  /**
   * A very basic test for the formula visitor, defines a visitor which gathers all found free
   * variables.
   */
  @Test
  public void testFormulaVisitor() {
    requireIntegers();
    IntegerFormula x = imgr.makeVariable("x");
    IntegerFormula y = imgr.makeVariable("y");
    IntegerFormula z = imgr.makeVariable("z");

    BooleanFormula f = bmgr.or(imgr.equal(z, imgr.add(x, y)), imgr.equal(x, imgr.add(z, y)));

    final Set<String> usedVariables = new HashSet<>();

    FormulaVisitor<TraversalProcess> nameExtractor =
        new DefaultFormulaVisitor<>() {
          @Override
          protected TraversalProcess visitDefault(Formula formula) {
            return TraversalProcess.CONTINUE;
          }

          @Override
          public TraversalProcess visitFreeVariable(Formula formula, String name) {
            usedVariables.add(name);
            return TraversalProcess.CONTINUE;
          }
        };
    mgr.visitRecursively(f, nameExtractor);
    assertThat(usedVariables).containsExactly("x", "y", "z");
  }

  private static final class CountingFormulaVisitor
      extends DefaultFormulaVisitor<TraversalProcess> {

    int amountOfNots = 0;
    int amountOfExists = 0;
    int amountOfForalls = 0;

    @Override
    protected TraversalProcess visitDefault(Formula formula) {
      return TraversalProcess.CONTINUE;
    }

    @Override
    public TraversalProcess visitQuantifier(
        BooleanFormula f, Quantifier q, List<Formula> boundVariables, BooleanFormula body) {
      if (q == Quantifier.EXISTS) {
        amountOfExists++;
      } else {
        amountOfForalls++;
      }
      return TraversalProcess.CONTINUE;
    }

    @Override
    public TraversalProcess visitFunction(
        Formula f, List<Formula> args, FunctionDeclaration<?> functionDeclaration) {
      if (functionDeclaration.getKind() == FunctionDeclarationKind.NOT) {
        amountOfNots++;
      }
      return TraversalProcess.CONTINUE;
    }
  }

  @Test
  public void testFormulaQuantifierExistsVisitor() {
    // Some solvers encode quantifiers as the negated other quantifier, and we don't ever want
    // to confuse those when traversing the formulas.

    requireQuantifiers();
    assume()
        .withMessage("Princess does not allow boolean quantification currently")
        .that(solverToUse())
        .isNotEqualTo(Solvers.PRINCESS);

    BooleanFormula x = bmgr.makeVariable("x");
    BooleanFormula y = bmgr.makeVariable("y");

    // Bssis is "EXISTS x: OR(x, y)".
    // y is free, x is bound, and there exists an x that fulfills the formula even if you negate
    // it in the body or the quantified formula or both.
    BooleanFormula fExists = qmgr.exists(x, bmgr.or(x, y));
    BooleanFormula fExistsNegatedBody = qmgr.exists(x, bmgr.not(bmgr.or(x, y)));
    BooleanFormula fNotExists = bmgr.not(fExists);
    BooleanFormula fNotExistsNegatedBody = bmgr.not(fExistsNegatedBody);

    CountingFormulaVisitor v1 = new CountingFormulaVisitor();
    mgr.visitRecursively(fExists, v1);
    assertThat(v1.amountOfExists).isEqualTo(1);
    assertThat(v1.amountOfForalls).isEqualTo(0);
    assertThat(v1.amountOfNots).isEqualTo(0);

    CountingFormulaVisitor v2 = new CountingFormulaVisitor();
    mgr.visitRecursively(fNotExists, v2);
    if (solverToUse() == Solvers.YICES2) {
      assertThat(v2.amountOfExists).isEqualTo(0);
      assertThat(v2.amountOfForalls).isEqualTo(1);
      assertThat(v2.amountOfNots).isEqualTo(2);
    } else {
      assertThat(v2.amountOfExists).isEqualTo(1);
      assertThat(v2.amountOfForalls).isEqualTo(0);
      assertThat(v2.amountOfNots).isEqualTo(1);
    }

    CountingFormulaVisitor v3 = new CountingFormulaVisitor();
    mgr.visitRecursively(fExistsNegatedBody, v3);
    if (solverToUse() == Solvers.YICES2) {
      assertThat(v3.amountOfExists).isEqualTo(1);
      assertThat(v3.amountOfForalls).isEqualTo(0);
      assertThat(v3.amountOfNots).isEqualTo(2);
    } else {
      assertThat(v3.amountOfExists).isEqualTo(1);
      assertThat(v3.amountOfForalls).isEqualTo(0);
      assertThat(v3.amountOfNots).isEqualTo(1);
    }

    CountingFormulaVisitor v4 = new CountingFormulaVisitor();
    mgr.visitRecursively(fNotExistsNegatedBody, v4);
    if (solverToUse() == Solvers.YICES2) {
      assertThat(v4.amountOfExists).isEqualTo(0);
      assertThat(v4.amountOfForalls).isEqualTo(1);
      assertThat(v4.amountOfNots).isEqualTo(0);
    } else {
      assertThat(v4.amountOfExists).isEqualTo(1);
      assertThat(v4.amountOfForalls).isEqualTo(0);
      assertThat(v4.amountOfNots).isEqualTo(2);
    }
  }

  @Test
  public void testFormulaQuantifierForallNegationVisitor() {
    // Some solvers encode quantifiers as the negated other quantifier, and we don't ever want
    // to confuse those when traversing the formulas.

    requireQuantifiers();
    assume()
        .withMessage("Princess does not allow boolean quantification currently")
        .that(solverToUse())
        .isNotEqualTo(Solvers.PRINCESS);

    BooleanFormula x = bmgr.makeVariable("x");
    BooleanFormula y = bmgr.makeVariable("y");

    // Basis is "FORALL x: OR(x, y)".
    // y is free, x is bound, and all x fulfill the formula as y can be true or false.
    // This holds for all negations as well.
    BooleanFormula fForall = qmgr.forall(x, bmgr.or(x, y));
    BooleanFormula fForallNegatedBody = qmgr.forall(x, bmgr.not(bmgr.or(x, y)));
    BooleanFormula fNotForall = bmgr.not(fForall);
    BooleanFormula fNotForallNegatedBody = bmgr.not(fForallNegatedBody);

    CountingFormulaVisitor v5 = new CountingFormulaVisitor();
    mgr.visitRecursively(fForall, v5);
    assertThat(v5.amountOfExists).isEqualTo(0);
    assertThat(v5.amountOfForalls).isEqualTo(1);
    assertThat(v5.amountOfNots).isEqualTo(0);

    CountingFormulaVisitor v6 = new CountingFormulaVisitor();
    mgr.visitRecursively(fNotForall, v6);
    if (solverToUse() == Solvers.YICES2) {
      assertThat(v6.amountOfExists).isEqualTo(1);
      assertThat(v6.amountOfForalls).isEqualTo(0);
      assertThat(v6.amountOfNots).isEqualTo(2);
    } else {
      assertThat(v6.amountOfExists).isEqualTo(0);
      assertThat(v6.amountOfForalls).isEqualTo(1);
      assertThat(v6.amountOfNots).isEqualTo(1);
    }

    CountingFormulaVisitor v7 = new CountingFormulaVisitor();
    mgr.visitRecursively(fForallNegatedBody, v7);
    if (solverToUse() == Solvers.YICES2) {
      assertThat(v7.amountOfExists).isEqualTo(0);
      assertThat(v7.amountOfForalls).isEqualTo(1);
      assertThat(v7.amountOfNots).isEqualTo(2);
    } else {
      assertThat(v7.amountOfExists).isEqualTo(0);
      assertThat(v7.amountOfForalls).isEqualTo(1);
      assertThat(v7.amountOfNots).isEqualTo(1);
    }

    CountingFormulaVisitor v8 = new CountingFormulaVisitor();
    mgr.visitRecursively(fNotForallNegatedBody, v8);
    if (solverToUse() == Solvers.YICES2) {
      assertThat(v8.amountOfExists).isEqualTo(1);
      assertThat(v8.amountOfForalls).isEqualTo(0);
      assertThat(v8.amountOfNots).isEqualTo(0);
    } else {
      assertThat(v8.amountOfExists).isEqualTo(0);
      assertThat(v8.amountOfForalls).isEqualTo(1);
      assertThat(v8.amountOfNots).isEqualTo(2);
    }
  }

  @Test
  public void testBooleanFormulaQuantifierHandling() throws Exception {
    requireQuantifiers();
    assume()
        .withMessage("Princess does not support quantifier over boolean variables")
        .that(solverToUse())
        .isNotEqualTo(Solvers.PRINCESS);
    assume()
        .withMessage("Yices2 quantifier support is very limited at the moment")
        .that(solverToUse())
        .isNotEqualTo(Solvers.YICES2);

    BooleanFormula x = bmgr.makeVariable("x");
    BooleanFormula constraint = qmgr.forall(ImmutableList.of(x), x);
    assertThatFormula(constraint).isUnsatisfiable();
    BooleanFormula newConstraint =
        bmgr.visit(constraint, new BooleanFormulaTransformationVisitor(mgr) {});
    assertThatFormula(newConstraint).isUnsatisfiable();
  }

  @Test
  public void testBooleanFormulaQuantifierRecursiveHandling() throws Exception {
    requireQuantifiers();
    assume()
        .withMessage("Princess does not support quantifier over boolean variables")
        .that(solverToUse())
        .isNotEqualTo(Solvers.PRINCESS);
    assume()
        .withMessage("Yices2 quantifier support is very limited at the moment")
        .that(solverToUse())
        .isNotEqualTo(Solvers.YICES2);

    BooleanFormula x = bmgr.makeVariable("x");
    BooleanFormula constraint = qmgr.forall(ImmutableList.of(x), x);
    assertThatFormula(constraint).isUnsatisfiable();
    BooleanFormula newConstraint =
        bmgr.transformRecursively(constraint, new BooleanFormulaTransformationVisitor(mgr) {});
    assertThatFormula(newConstraint).isUnsatisfiable();
  }

  // Same as testBooleanFormulaQuantifierHandling but with Ints
  @Test
  public void testIntegerFormulaQuantifierHandlingUNSAT() throws Exception {
    requireQuantifiers();
    requireIntegers();
    assume()
        .withMessage("Yices2 quantifier support is very limited at the moment")
        .that(solverToUse())
        .isNotEqualTo(Solvers.YICES2);

    IntegerFormula x = imgr.makeVariable("x");
    BooleanFormula xEq1 = bmgr.not(imgr.equal(imgr.makeNumber(1), x));
    BooleanFormula constraint = qmgr.forall(ImmutableList.of(x), xEq1);
    assertThatFormula(constraint).isUnsatisfiable();
    BooleanFormula newConstraint =
        bmgr.visit(constraint, new BooleanFormulaTransformationVisitor(mgr) {});
    assertThatFormula(newConstraint).isUnsatisfiable();
  }

  @Test
  public void testIntegerFormulaQuantifierHandlingTrivialSAT() throws Exception {
    requireQuantifiers();
    requireIntegers();

    IntegerFormula x = imgr.makeVariable("x");
    BooleanFormula xEqx = imgr.equal(x, x);
    BooleanFormula constraint = qmgr.forall(ImmutableList.of(x), xEqx);
    assertThatFormula(constraint).isSatisfiable();
    BooleanFormula newConstraint =
        bmgr.visit(constraint, new BooleanFormulaTransformationVisitor(mgr) {});
    assertThatFormula(newConstraint).isSatisfiable();
  }

  @Test
  public void testIntegerFormulaQuantifierSymbolsExtraction() {
    requireQuantifiers();
    requireIntegers();

    IntegerFormula x = imgr.makeVariable("x");
    IntegerFormula y = imgr.makeVariable("y");
    BooleanFormula xEqy = imgr.equal(x, y);
    // (x=y) && EX x: (X=y)
    BooleanFormula constraint = bmgr.and(xEqy, qmgr.forall(ImmutableList.of(x), xEqy));

    // The variable extraction should visit "x" and "y" only once,
    // otherwise AbstractFormulaManager#extractVariables might throw an exception,
    // when building an ImmutableMap.
    Map<String, Formula> vars = mgr.extractVariables(constraint);
    assertThat(vars).hasSize(2);
    assertThat(vars).containsEntry(x.toString(), x);
    assertThat(vars).containsEntry(y.toString(), y);
    Map<String, Formula> varsAndUfs = mgr.extractVariablesAndUFs(constraint);
    assertThat(varsAndUfs).hasSize(2);
    assertThat(varsAndUfs).containsEntry(x.toString(), x);
    assertThat(varsAndUfs).containsEntry(y.toString(), y);
  }

  @Test
  public void testIntegerFormulaQuantifierHandlingTrivialUNSAT() throws Exception {
    requireQuantifiers();
    requireIntegers();

    IntegerFormula x = imgr.makeVariable("x");
    BooleanFormula notxEqx = bmgr.not(imgr.equal(x, x));
    BooleanFormula constraint = qmgr.forall(ImmutableList.of(x), notxEqx);
    assertThatFormula(constraint).isUnsatisfiable();
    BooleanFormula newConstraint =
        bmgr.visit(constraint, new BooleanFormulaTransformationVisitor(mgr) {});
    assertThatFormula(newConstraint).isUnsatisfiable();
  }

  // The idea is to test quantifier (with bound variables),
  // such that they might fail to reconstruct the bound vars properly.
  // One of such failures may occur when the inner variables are substituted with outer vars.
  // exists x . ( forall x . (x = 1))
  // This is UNSAT as exists x_1 . ( forall x_2 . ( x_2 = 1 )).
  // If however the bound var x is inproperly substituted this might happen:
  // exists x_1 . ( forall x_2 . ( x_1 = 1 )) which is SAT
  @Test
  public void testNestedIntegerFormulaQuantifierHandling() throws Exception {
    requireQuantifiers();
    requireIntegers();
    assume()
        .withMessage("Yices2 quantifier support is very limited at the moment")
        .that(solverToUse())
        .isNotEqualTo(Solvers.YICES2);

    IntegerFormula x = imgr.makeVariable("x");
    BooleanFormula xEq1 = imgr.equal(x, imgr.makeNumber(1));
    BooleanFormula constraint =
        qmgr.exists(ImmutableList.of(x), qmgr.forall(ImmutableList.of(x), xEq1));
    assertThatFormula(constraint).isUnsatisfiable();
    BooleanFormula newConstraint =
        bmgr.visit(constraint, new BooleanFormulaTransformationVisitor(mgr) {});
    assertThatFormula(newConstraint).isUnsatisfiable();
  }

  // Same as testNestedIntegerFormulaQuantifierHandling but with a recursive visitor
  @Test
  public void testNestedIntegerFormulaQuantifierRecursiveHandling() throws Exception {
    requireQuantifiers();
    requireIntegers();
    assume()
        .withMessage("Yices2 quantifier support is very limited at the moment")
        .that(solverToUse())
        .isNotEqualTo(Solvers.YICES2);

    IntegerFormula x = imgr.makeVariable("x");
    BooleanFormula xEq1 = imgr.equal(x, imgr.makeNumber(1));
    BooleanFormula constraint =
        qmgr.exists(ImmutableList.of(x), qmgr.forall(ImmutableList.of(x), xEq1));
    assertThatFormula(constraint).isUnsatisfiable();
    BooleanFormula newConstraint =
        bmgr.transformRecursively(constraint, new BooleanFormulaTransformationVisitor(mgr) {});
    assertThatFormula(newConstraint).isUnsatisfiable();
  }

  @Test
  public void testVisitingTrue() {

    // Check that "true" is correctly treated as a constant.
    BooleanFormula t = bmgr.makeBoolean(true);
    final List<Boolean> containsTrue = new ArrayList<>();
    mgr.visitRecursively(
        t,
        new DefaultFormulaVisitor<>() {
          @Override
          protected TraversalProcess visitDefault(Formula f) {
            return TraversalProcess.CONTINUE;
          }

          @Override
          public TraversalProcess visitConstant(Formula f, Object o) {
            if (f.equals(bmgr.makeBoolean(true))) {
              containsTrue.add(true);
            }
            return TraversalProcess.CONTINUE;
          }
        });
    assertThat(containsTrue).isNotEmpty();
  }

  @Test
  public void testCorrectFunctionNames() {
    BooleanFormula a = bmgr.makeVariable("a");
    BooleanFormula b = bmgr.makeVariable("b");
    BooleanFormula ab = bmgr.and(a, b);

    final Set<String> found = new HashSet<>();
    mgr.visitRecursively(
        ab,
        new DefaultFormulaVisitor<>() {

          @Override
          protected TraversalProcess visitDefault(Formula f) {
            return TraversalProcess.CONTINUE;
          }

          @Override
          public TraversalProcess visitFunction(
              Formula f, List<Formula> args, FunctionDeclaration<?> functionDeclaration) {

            found.add(functionDeclaration.getName());

            return TraversalProcess.CONTINUE;
          }

          @Override
          public TraversalProcess visitFreeVariable(Formula f, String name) {
            found.add(name);
            return TraversalProcess.CONTINUE;
          }
        });

    assertThat(found).containsAtLeast("a", "b");
    assertThat(found).hasSize(3); // all the above plus the boolean "and" function
    assertThat(found).doesNotContain(ab.toString());
  }

  @Test
  public void recursiveTransformationVisitorTest() throws Exception {
    requireIntegers();

    BooleanFormula f =
        bmgr.or(
            imgr.equal(
                imgr.add(imgr.makeVariable("x"), imgr.makeVariable("y")), imgr.makeNumber(1)),
            imgr.equal(imgr.makeVariable("z"), imgr.makeNumber(10)));
    BooleanFormula transformed =
        mgr.transformRecursively(
            f,
            new FormulaTransformationVisitor(mgr) {
              @Override
              public Formula visitFreeVariable(Formula formula, String name) {
                return mgr.makeVariable(mgr.getFormulaType(formula), name + "'");
              }
            });
    assertThatFormula(transformed)
        .isEquivalentTo(
            bmgr.or(
                imgr.equal(
                    imgr.add(imgr.makeVariable("x'"), imgr.makeVariable("y'")), imgr.makeNumber(1)),
                imgr.equal(imgr.makeVariable("z'"), imgr.makeNumber(10))));
  }

  @Test
  public void recursiveTransformationVisitorTest2() throws Exception {
    requireIntegers();
    BooleanFormula f = imgr.equal(imgr.makeVariable("y"), imgr.makeNumber(1));
    BooleanFormula transformed =
        mgr.transformRecursively(
            f,
            new FormulaTransformationVisitor(mgr) {
              @Override
              public Formula visitFreeVariable(Formula formula, String name) {
                return mgr.makeVariable(mgr.getFormulaType(formula), name + "'");
              }
            });
    assertThatFormula(transformed)
        .isEquivalentTo(imgr.equal(imgr.makeVariable("y'"), imgr.makeNumber(1)));
  }

  @Test
  public void booleanRecursiveTraversalTest() {
    requireIntegers();
    BooleanFormula f =
        bmgr.or(
            bmgr.and(bmgr.makeVariable("x"), bmgr.makeVariable("y")),
            bmgr.and(
                bmgr.makeVariable("z"),
                bmgr.makeVariable("d"),
                imgr.equal(imgr.makeVariable("gg"), imgr.makeNumber(5))));
    final Set<String> foundVars = new HashSet<>();
    bmgr.visitRecursively(
        f,
        new DefaultBooleanFormulaVisitor<>() {
          @Override
          protected TraversalProcess visitDefault() {
            return TraversalProcess.CONTINUE;
          }

          @Override
          public TraversalProcess visitAtom(
              BooleanFormula atom, FunctionDeclaration<BooleanFormula> funcDecl) {
            if (funcDecl.getKind() == FunctionDeclarationKind.VAR) {
              foundVars.add(funcDecl.getName());
            }
            return TraversalProcess.CONTINUE;
          }
        });
    assertThat(foundVars).containsExactly("x", "y", "z", "d");
  }

  @Test
  public void testTransformationInsideQuantifiers() {
    requireQuantifiers();
    // TODO Maybe rewrite using quantified integer variable to allow testing with Princess
    assume()
        .withMessage("Princess does not support quantifier over boolean variables")
        .that(solverToUse())
        .isNotEqualTo(Solvers.PRINCESS);

    BooleanFormula[] usedVars =
        Stream.of("a", "b", "c", "d", "e", "f")
            .map(var -> bmgr.makeVariable(var))
            .toArray(BooleanFormula[]::new);
    Fuzzer fuzzer = new Fuzzer(mgr, new Random(0));
    List<BooleanFormula> quantifiedVars = ImmutableList.of(bmgr.makeVariable("a"));
    BooleanFormula body = fuzzer.fuzz(30, usedVars);
    BooleanFormula f = qmgr.forall(quantifiedVars, body);
    BooleanFormula transformed =
        bmgr.transformRecursively(
            f,
            new BooleanFormulaTransformationVisitor(mgr) {
              @Override
              public BooleanFormula visitAtom(
                  BooleanFormula pAtom, FunctionDeclaration<BooleanFormula> decl) {
                if (decl.getKind() == FunctionDeclarationKind.VAR) {
                  // Uppercase all variables.
                  return bmgr.makeVariable(decl.getName().toUpperCase(Locale.getDefault()));
                } else {
                  return pAtom;
                }
              }
            });
    assertThat(
            mgr.extractVariables(transformed).keySet().stream()
                .allMatch(pS -> pS.equals(pS.toUpperCase(Locale.getDefault()))))
        .isTrue();
  }

  @Test
  public void testTransformationInsideQuantifiersWithTrue()
      throws SolverException, InterruptedException {
    requireQuantifiers();
    requireIntegers();
    requireQuantifierElimination();

    List<IntegerFormula> quantifiedVars = ImmutableList.of(imgr.makeVariable("x"));
    BooleanFormula body = bmgr.makeTrue();
    BooleanFormula f = qmgr.exists(quantifiedVars, body);
    BooleanFormula transformed = qmgr.eliminateQuantifiers(f);
    assertThat(mgr.extractVariablesAndUFs(transformed)).isEmpty();
    assertThatFormula(transformed).isEquivalentTo(body);
  }

  @Test
  public void testTransformationInsideQuantifiersWithFalse()
      throws SolverException, InterruptedException {
    requireQuantifiers();
    requireIntegers();
    requireQuantifierElimination();

    List<IntegerFormula> quantifiedVars = ImmutableList.of(imgr.makeVariable("x"));
    BooleanFormula body = bmgr.makeFalse();
    BooleanFormula f = qmgr.exists(quantifiedVars, body);
    BooleanFormula transformed = qmgr.eliminateQuantifiers(f);
    assertThat(mgr.extractVariablesAndUFs(transformed)).isEmpty();
    assertThatFormula(transformed).isEquivalentTo(body);
  }

  @Test
  public void testTransformationInsideQuantifiersWithVariable()
      throws SolverException, InterruptedException {
    requireQuantifiers();
    requireIntegers();
    requireQuantifierElimination();

    List<IntegerFormula> quantifiedVars = ImmutableList.of(imgr.makeVariable("x"));
    BooleanFormula body = bmgr.makeVariable("b");
    BooleanFormula f = qmgr.exists(quantifiedVars, body);
    BooleanFormula transformed = qmgr.eliminateQuantifiers(f);
    assertThat(mgr.extractVariablesAndUFs(transformed)).containsEntry("b", body);
    assertThatFormula(transformed).isEquivalentTo(body);
  }

  /**
   * SMT-LIB2 query for "forall b'. (b' | b)": The body contains the free variable b, although the
   * quantifier binds a variable with the same name. As a quantifier shadows a free variable with
   * the same name in its body, we insert the free variable with a let-binding from outside.
   */
  private static final String FORALL_WITH_NAME_CLASH_QUERY =
      "(declare-fun b () Bool)(assert (let ((x b)) (forall ((b Bool)) (or b x))))";

  /**
   * SMT-LIB2 query for "forall b'. (b' | b | n1)", like {@link #FORALL_WITH_NAME_CLASH_QUERY} with
   * an additional free variable whose name is the parameter.
   */
  private static final String FORALL_WITH_NAME_CLASH_AND_ONE_VARIABLE_QUERY =
      "(declare-fun b () Bool)(declare-fun %1$s () Bool)"
          + "(assert (let ((x b)) (forall ((b Bool)) (or b x %1$s))))";

  /**
   * SMT-LIB2 query for "forall b'. (b' | b | n1 | n2)", like {@link #FORALL_WITH_NAME_CLASH_QUERY}
   * with two additional free variables whose names are the parameters.
   */
  private static final String FORALL_WITH_NAME_CLASH_AND_TWO_VARIABLES_QUERY =
      "(declare-fun b () Bool)(declare-fun %1$s () Bool)(declare-fun %2$s () Bool)"
          + "(assert (let ((x b)) (forall ((b Bool)) (or b x %1$s %2$s))))";

  /**
   * SMT-LIB2 query for "forall b', n1. (b' | n1 | b)", like {@link #FORALL_WITH_NAME_CLASH_QUERY}
   * with a second bound variable whose name is the parameter.
   */
  private static final String FORALL_WITH_NAME_CLASH_AND_SECOND_BOUND_VARIABLE_QUERY =
      "(declare-fun b () Bool)"
          + "(assert (let ((x b)) (forall ((b Bool) (%1$s Bool)) (or b %1$s x))))";

  /**
   * SMT-LIB2 query for "forall c. (!c | forall c'. (c' | (c & q)))", which is equivalent to q. Both
   * quantifiers bind a variable with the name c, and the body of the inner quantified formula uses
   * the variable of the outer quantifier (inserted with a let-binding).
   */
  private static final String NESTED_FORALL_WITH_NAME_CLASH_QUERY =
      "(declare-fun q () Bool)"
          + "(assert (forall ((c Bool)) (let ((x c))"
          + " (or (not x) (forall ((c Bool)) (or c (and x q)))))))";

  @Test
  public void testVisitQuantifierWithFreeVariableNamedLikeBoundVariable()
      throws SolverException, InterruptedException {
    requireQuantifiers();
    requireParser();

    // Round 1: the visitor must not provide b for the bound variable.
    // forall b'. (b' | b)
    BooleanFormula formula = mgr.parse(FORALL_WITH_NAME_CLASH_QUERY);
    List<Formula> boundVariables = checkBoundVariablesAreDistinctFromFreeVariables(formula, "b");
    assertThat(boundVariables).hasSize(1);
    String name1 = getVariableName(boundVariables.get(0));

    // Round 2: The name that the visitor used in round 1 is the name of a free variable now.
    // The visitor must use neither b nor this name.
    // forall b'. (b' | b | name1)
    formula = mgr.parse(FORALL_WITH_NAME_CLASH_AND_ONE_VARIABLE_QUERY.formatted(name1));
    boundVariables = checkBoundVariablesAreDistinctFromFreeVariables(formula, "b", name1);
    assertThat(boundVariables).hasSize(1);
    String name2 = getVariableName(boundVariables.get(0));

    // Round 3: the same again with the name from round 2.
    // forall b'. (b' | b | name1 | name2)
    formula = mgr.parse(FORALL_WITH_NAME_CLASH_AND_TWO_VARIABLES_QUERY.formatted(name1, name2));
    boundVariables = checkBoundVariablesAreDistinctFromFreeVariables(formula, "b", name1, name2);
    assertThat(boundVariables).hasSize(1);
  }

  @Test
  public void testVisitQuantifierWithMultipleBoundVariablesAndNameClash()
      throws SolverException, InterruptedException {
    requireQuantifiers();
    requireParser();

    // Get the name that the visitor uses for the bound variable instead of b.
    List<Formula> boundVariables =
        checkBoundVariablesAreDistinctFromFreeVariables(
            mgr.parse(FORALL_WITH_NAME_CLASH_QUERY), "b");
    assertThat(boundVariables).hasSize(1);
    String name1 = getVariableName(boundVariables.get(0));

    // This name is the name of the second bound variable now. The visitor must not use it
    // for the first bound variable, otherwise both bound variables are the same variable.
    // forall b', name1. (b' | name1 | b)
    BooleanFormula formula =
        mgr.parse(FORALL_WITH_NAME_CLASH_AND_SECOND_BOUND_VARIABLE_QUERY.formatted(name1));
    boundVariables = checkBoundVariablesAreDistinctFromFreeVariables(formula, "b");
    assertThat(boundVariables).hasSize(2);
  }

  @Test
  public void testVisitNestedQuantifiersWithNameClash()
      throws SolverException, InterruptedException {
    requireQuantifiers();
    requireParser();

    // The formula does not contain a free variable c. However, when visiting the outer quantified
    // formula, its bound variable c is provided as a free variable in the body, and thus also in
    // the body of the inner quantified formula, which binds another variable c.
    // forall c. (!c | forall c'. (c' | (c & q)))
    BooleanFormula formula = mgr.parse(NESTED_FORALL_WITH_NAME_CLASH_QUERY);
    List<Formula> boundVariables = checkBoundVariablesAreDistinctFromFreeVariables(formula, "q");
    assertThat(boundVariables).hasSize(2);
  }

  @Test
  public void testVisitQuantifierWithNameClashAfterSubstitution()
      throws SolverException, InterruptedException {
    requireQuantifiers();
    // TODO: https://github.com/sosy-lab/java-smt/issues/472
    //  Princess does not support quantification over Boolean variables.
    assume()
        .withMessage(
            "Solver %s does not support quantification over Boolean variables", solverToUse())
        .that(solverToUse())
        .isNotEqualTo(Solvers.PRINCESS);
    // TODO: https://github.com/sosy-lab/java-smt/issues/760
    //  The solver-independent substitution does not rename bound variables and returns
    //  "forall b. (b | b)", i.e., a formula without the free variable b. Remove this assumption
    //  once the substitution avoids variable capture. Note that it then renames the bound variable
    //  itself, thus this test no longer checks the visitors of these solvers (for Bitwuzla, the
    //  tests above do).
    assume()
        .withMessage("Substitution in solver %s does not avoid variable capture", solverToUse())
        .that(solverToUse())
        .isNoneOf(Solvers.CVC4, Solvers.BITWUZLA, Solvers.YICES2);

    BooleanFormula b = bmgr.makeVariable("b");
    BooleanFormula q = bmgr.makeVariable("q");

    // The solver substitutes within the quantified formula and keeps the name of the bound
    // variable: (forall b. (b | q))[q := b]  ==>  forall b'. (b' | b)
    // This also covers solvers without a parser for the queries of the tests above.
    BooleanFormula formula = mgr.substitute(qmgr.forall(b, bmgr.or(b, q)), ImmutableMap.of(q, b));
    List<Formula> boundVariables = checkBoundVariablesAreDistinctFromFreeVariables(formula, "b");
    assertThat(boundVariables).hasSize(1);
  }

  /**
   * Check that the visitor provides bound variables for the quantified formulas in the given
   * formula that can be distinguished from all free variables.
   *
   * <p>This check requires that every variable is used in the body of all quantified formulas in
   * its scope, as it does not allow a bound variable to have the name of any variable in whose
   * scope it is bound.
   *
   * @param pFreeVariables the names of all free variables of the formula.
   * @return the bound variables of all quantified formulas, from the outermost to the innermost.
   */
  @CanIgnoreReturnValue
  private List<Formula> checkBoundVariablesAreDistinctFromFreeVariables(
      BooleanFormula pFormula, String... pFreeVariables)
      throws SolverException, InterruptedException {
    Set<String> freeVariables = Set.of(pFreeVariables);

    // No bound variable has the name of a variable that is free in the body, ...
    List<Formula> boundVariables = new ArrayList<>();
    collectBoundVariablesWithUnusedNames(pFormula, freeVariables, boundVariables);
    // ... thus all free variables are still found, ...
    assertThat(mgr.extractVariables(pFormula).keySet()).containsExactlyElementsIn(freeVariables);
    // ... and rebuilding the formula from the visited parts does not change its meaning.
    BooleanFormula rebuilt =
        mgr.transformRecursively(pFormula, new FormulaTransformationVisitor(mgr) {});
    assertThatFormula(rebuilt).isEquivalentTo(pFormula);

    // The visitor provides the same bound variables when visiting the formula again.
    List<Formula> boundVariablesOfSecondVisit = new ArrayList<>();
    collectBoundVariablesWithUnusedNames(pFormula, freeVariables, boundVariablesOfSecondVisit);
    assertThat(boundVariablesOfSecondVisit).isEqualTo(boundVariables);

    return boundVariables;
  }

  /**
   * Collect the bound variables of all quantified formulas in the given formula, and check that no
   * bound variable has the name of a variable that is visible where it is bound.
   *
   * @param pVisibleVariables the names of the free variables of the formula, including variables
   *     that are bound by enclosing quantified formulas (the visitor provides them as free
   *     variables in the body).
   */
  private void collectBoundVariablesWithUnusedNames(
      Formula pFormula, Set<String> pVisibleVariables, List<Formula> pBoundVariables) {
    mgr.visitRecursively(
        pFormula,
        new DefaultFormulaVisitor<>() {
          @Override
          protected TraversalProcess visitDefault(Formula f) {
            return TraversalProcess.CONTINUE;
          }

          @Override
          public TraversalProcess visitQuantifier(
              BooleanFormula f,
              Quantifier quantifier,
              List<Formula> boundVariables,
              BooleanFormula body) {
            Set<String> visibleVariablesInBody = new LinkedHashSet<>(pVisibleVariables);
            for (Formula boundVariable : boundVariables) {
              String name = getVariableName(boundVariable);
              assertWithMessage("bound variable of %s", f)
                  .that(visibleVariablesInBody)
                  .doesNotContain(name);
              visibleVariablesInBody.add(name);
              pBoundVariables.add(boundVariable);
            }
            // The body is a new scope with more visible variables.
            collectBoundVariablesWithUnusedNames(body, visibleVariablesInBody, pBoundVariables);
            return TraversalProcess.SKIP;
          }
        });
  }

  private String getVariableName(Formula pVariable) {
    return Iterables.getOnlyElement(mgr.extractVariables(pVariable).keySet());
  }

  @Test
  public void extractionTest1() {
    requireIntegers();
    IntegerFormula v = imgr.makeVariable("v");
    BooleanFormula q = fmgr.declareAndCallUF("q", FormulaType.BooleanType, v);
    Map<String, Formula> mapping = mgr.extractVariablesAndUFs(q);
    assertThat(mapping).hasSize(2);
    assertThat(mapping).containsEntry("v", v);
    assertThat(mapping).containsEntry("q", q);
  }

  @Test
  public void extractionTest2() {
    requireIntegers();
    // the same as above, but with nullary UF.
    IntegerFormula v = fmgr.declareAndCallUF("v", FormulaType.IntegerType);
    BooleanFormula q = fmgr.declareAndCallUF("q", FormulaType.BooleanType, v);
    Map<String, Formula> mapping = mgr.extractVariablesAndUFs(q);
    Map<String, Formula> mapping2 = mgr.extractVariables(q);

    // all solvers must provide all symbols
    assertThat(mapping).hasSize(2);
    assertThat(mapping).containsEntry("v", v);
    assertThat(mapping).containsEntry("q", q);

    // for nullary UFs we expect a single symbol
    assertThat(mapping2).hasSize(1);
    assertThat(mapping2).containsEntry("v", v);
  }

  private final FormulaVisitor<Formula> plainFunctionVisitor =
      new DefaultFormulaVisitor<>() {

        @Override
        public Formula visitFunction(
            Formula pF, List<Formula> args, FunctionDeclaration<?> pFunctionDeclaration) {
          return fmgr.callUF(pFunctionDeclaration, args);
        }

        @Override
        protected Formula visitDefault(Formula pF) {
          return pF;
        }
      };

  @Test
  public void visitBooleanOperationWithMoreArgsTest() throws SolverException, InterruptedException {
    BooleanFormula u = bmgr.makeVariable("u");
    BooleanFormula v = bmgr.makeVariable("v");
    BooleanFormula w = bmgr.makeVariable("w");
    BooleanFormula fAnd = bmgr.and(u, v, w);
    BooleanFormula fOr = bmgr.or(u, v, w);

    Formula transformedAnd = mgr.visit(fAnd, plainFunctionVisitor);
    assertThatFormula((BooleanFormula) transformedAnd).isEquisatisfiableTo(fAnd);

    Formula transformedOr = mgr.visit(fOr, plainFunctionVisitor);
    assertThatFormula((BooleanFormula) transformedOr).isEquisatisfiableTo(fOr);
  }

  @Test
  public void visitArithmeticOperationWithMoreArgsTest()
      throws SolverException, InterruptedException {
    requireIntegers();
    requireParser();

    // INFO: OpenSMT does not support mixed integer-real logic. So we changed the types of bb and
    // cc.
    String abc =
        "(declare-fun aa () Int) (declare-fun bb () Int)"
            + "(declare-fun cc () Int) (declare-fun dd () Int)";
    BooleanFormula sum = mgr.parse(abc + "(assert (= 0 (+ aa bb cc dd)))");
    BooleanFormula equals = mgr.parse(abc + "(assert (= aa bb cc dd))");
    BooleanFormula distinct = mgr.parse(abc + "(assert (distinct aa bb cc dd))");
    BooleanFormula less = mgr.parse(abc + "(assert (< aa bb cc dd))");
    BooleanFormula lessEquals = mgr.parse(abc + "(assert (<= aa bb cc dd))");
    BooleanFormula greater = mgr.parse(abc + "(assert (> aa bb cc dd))");
    BooleanFormula greaterEquals = mgr.parse(abc + "(assert (>= aa bb cc dd))");

    for (BooleanFormula bf :
        ImmutableList.of(sum, equals, distinct, less, lessEquals, greater, greaterEquals)) {
      Formula transformed = mgr.visit(bf, plainFunctionVisitor);
      assertThatFormula((BooleanFormula) transformed).isEquisatisfiableTo(bf);
    }
  }

  @Test
  public void extractionArguments() {
    requireIntegers();

    // Create the variables and uf
    IntegerFormula a = imgr.makeVariable("a");
    IntegerFormula b = imgr.makeVariable("b");
    IntegerFormula ab = imgr.add(a, b);
    BooleanFormula uf = fmgr.declareAndCallUF("testFunc", FormulaType.BooleanType, a, b, ab);

    FormulaVisitor<Collection<Formula>> argCollectingVisitor =
        new DefaultFormulaVisitor<>() {

          final Collection<Formula> usedArgs = new LinkedHashSet<>();

          @Override
          public Collection<Formula> visitFunction(
              Formula pF, List<Formula> args, FunctionDeclaration<?> pFunctionDeclaration) {
            usedArgs.addAll(args);
            return usedArgs;
          }

          @Override
          protected Collection<Formula> visitDefault(Formula pF) {
            return usedArgs;
          }
        };

    Collection<Formula> usedArgs = mgr.visit(uf, argCollectingVisitor);

    assertThat(usedArgs).hasSize(3);
    assertThat(usedArgs).containsExactly(a, b, ab);

    Map<String, Formula> vars = mgr.extractVariables(uf);
    assertThat(vars).hasSize(2);
    assertThat(vars.keySet()).containsExactly("a", "b");

    Map<String, Formula> varsUfs = mgr.extractVariablesAndUFs(uf);
    assertThat(varsUfs).hasSize(3);
    assertThat(varsUfs.keySet()).containsExactly("a", "b", "testFunc");
  }

  @Test
  public void extractionDeclarations() {
    requireIntegers();

    // Create the variables and uf
    IntegerFormula a = imgr.makeVariable("a");
    IntegerFormula b = imgr.makeVariable("b");
    IntegerFormula ab = imgr.add(a, b);
    BooleanFormula uf1 = fmgr.declareAndCallUF("testFunc", FormulaType.BooleanType, a, b, ab);
    BooleanFormula uf2 = fmgr.declareAndCallUF("testFunc", FormulaType.BooleanType, ab, b, a);
    BooleanFormula f = bmgr.and(uf1, uf2);

    final Collection<Formula> usedArgs = new LinkedHashSet<>();
    final List<FunctionDeclaration<?>> usedDecls = new ArrayList<>();

    FormulaVisitor<TraversalProcess> argCollectingVisitor =
        new DefaultFormulaVisitor<>() {

          @Override
          public TraversalProcess visitFunction(
              Formula pF, List<Formula> args, FunctionDeclaration<?> pFunctionDeclaration) {
            usedArgs.addAll(args);
            usedDecls.add(pFunctionDeclaration);
            return visitDefault(pF);
          }

          @Override
          protected TraversalProcess visitDefault(Formula pF) {
            return TraversalProcess.CONTINUE;
          }
        };

    mgr.visitRecursively(f, argCollectingVisitor);

    // check general stuff about variables, copied from above
    assertThat(usedArgs).hasSize(5);
    assertThat(usedArgs).containsExactly(uf1, uf2, a, b, ab);

    Map<String, Formula> vars = mgr.extractVariables(f);
    assertThat(vars).hasSize(2);
    assertThat(vars.keySet()).containsExactly("a", "b");

    Map<String, Formula> varsUfs = mgr.extractVariablesAndUFs(f);
    assertThat(varsUfs).hasSize(3);
    assertThat(varsUfs.keySet()).containsExactly("a", "b", "testFunc");

    // check correct traversal order of the functions
    assertThat(usedDecls).hasSize(4);
    assertThat(usedDecls.get(0).getKind()).isEqualTo(FunctionDeclarationKind.AND);
    assertThat(usedDecls.get(1).getName()).isEqualTo("testFunc");
    assertThat(usedDecls.get(2).getKind()).isEqualTo(FunctionDeclarationKind.ADD);
    assertThat(usedDecls.get(3).getName()).isEqualTo("testFunc");

    // check UF-equality. This check went wrong in CVC4 and was fixed.
    assertThat(usedDecls.get(1)).isEqualTo(usedDecls.get(3));
  }

  @Test
  public void testSl() throws SolverException, InterruptedException {
    requireSeparationLogic();

    // check constants
    ConstantsVisitor visitor = new ConstantsVisitor(true);
    mgr.visit(slmgr.makePointsTo(imgr.makeNumber(3), imgr.makeNumber(5)), visitor);
    assertThat(visitor.found).containsExactly(BigInteger.valueOf(3), BigInteger.valueOf(5));

    // check variables
    ImmutableMap<String, Formula> vars =
        mgr.extractVariables(
            slmgr.makePointsTo(imgr.makeVariable("pointer"), imgr.makeVariable("value")));
    assertThat(vars.keySet()).containsExactly("pointer", "value");

    // check trasnformation
    BooleanFormula f =
        slmgr.makeStar(
            slmgr.makePointsTo(imgr.makeNumber(3), imgr.makeNumber(5)),
            slmgr.makePointsTo(imgr.makeVariable("pointer"), imgr.makeVariable("value")));
    BooleanFormula f2 = mgr.transformRecursively(f, new FormulaTransformationVisitor(mgr) {});
    assertThat(f2).isEqualTo(f);
    assertThatFormula(f).isEquivalentTo(f2);
  }

  @Test
  public void testQuantifierAndBoundVariablesWithIntegers() {
    requireQuantifiers();
    requireArrays();
    requireIntegers();
    requireVisitor();

    IntegerFormula four = imgr.makeNumber(4);
    IntegerFormula var1 = imgr.makeVariable("var1");
    IntegerFormula var2 = imgr.makeVariable("var2");
    IntegerFormula var3 = imgr.makeVariable("var3");

    ArrayFormula<IntegerFormula, IntegerFormula> array1 =
        amgr.makeArray("array1", FormulaType.IntegerType, FormulaType.IntegerType);
    ArrayFormula<IntegerFormula, IntegerFormula> array2 =
        amgr.makeArray("array2", FormulaType.IntegerType, FormulaType.IntegerType);

    IntegerFormula bvIndex = imgr.add(var2, imgr.multiply(four, var1));
    BooleanFormula body = amgr.equivalence(array2, amgr.store(array1, bvIndex, var3));

    List<? extends Formula> freeVars = ImmutableList.of(var2, var3, array2);
    List<? extends Formula> boundVars = ImmutableList.of(var1, array1);
    List<? extends Formula> allVars = ImmutableList.of(var1, var2, var3, array1, array2);
    Map<String, Formula> variablesInBody = mgr.extractVariables(body);
    assertThat(variablesInBody.values()).containsExactlyElementsIn(allVars);

    for (Quantifier quantifier : Quantifier.values()) {
      BooleanFormula quantifiedFormula = qmgr.mkQuantifier(quantifier, boundVars, body);

      Map<String, Formula> variablesInQuantifiedFormula = mgr.extractVariables(quantifiedFormula);
      Map<String, Formula> variablesAndUFsInQuantifiedFormula =
          mgr.extractVariablesAndUFs(quantifiedFormula);

      assertThat(variablesAndUFsInQuantifiedFormula).isEqualTo(variablesInQuantifiedFormula);
      assertThat(variablesInQuantifiedFormula.values()).containsExactlyElementsIn(freeVars);
      assertThat(variablesInQuantifiedFormula.values()).containsNoneIn(boundVars);

      // TODO: add collection of bound variables through new visitor implementation and test
      //  failure of the old
    }
  }

  @Test
  public void testQuantifierAndBoundVariablesWithBitvectors() {
    requireQuantifiers();
    requireArrays();
    requireBitvectors();
    requireVisitor();

    int bvLen = 32;
    BitvectorType bvType = FormulaType.getBitvectorTypeWithSize(bvLen);

    BitvectorFormula four = bvmgr.makeBitvector(bvLen, 4);
    BitvectorFormula var1 = bvmgr.makeVariable(bvType, "var1");
    BitvectorFormula var2 = bvmgr.makeVariable(bvType, "var2");
    BitvectorFormula var3 = bvmgr.makeVariable(bvType, "var3");

    ArrayFormula<BitvectorFormula, BitvectorFormula> array1 =
        amgr.makeArray("array1", bvType, bvType);
    ArrayFormula<BitvectorFormula, BitvectorFormula> array2 =
        amgr.makeArray("array2", bvType, bvType);

    BitvectorFormula bvIndex = bvmgr.add(var2, bvmgr.multiply(four, var1));
    BooleanFormula body = amgr.equivalence(array2, amgr.store(array1, bvIndex, var3));

    List<? extends Formula> freeVars = ImmutableList.of(var2, var3, array2);
    List<? extends Formula> boundVars = ImmutableList.of(var1, array1);
    List<? extends Formula> allVars = ImmutableList.of(var1, var2, var3, array1, array2);
    Map<String, Formula> variablesInBody = mgr.extractVariables(body);
    assertThat(variablesInBody.values()).containsExactlyElementsIn(allVars);

    for (Quantifier quantifier : Quantifier.values()) {
      BooleanFormula quantifiedFormula = qmgr.mkQuantifier(quantifier, boundVars, body);

      Map<String, Formula> variablesInQuantifiedFormula = mgr.extractVariables(quantifiedFormula);
      Map<String, Formula> variablesAndUFsInQuantifiedFormula =
          mgr.extractVariablesAndUFs(quantifiedFormula);

      assertThat(variablesAndUFsInQuantifiedFormula).isEqualTo(variablesInQuantifiedFormula);
      assertThat(variablesInQuantifiedFormula.values()).containsExactlyElementsIn(freeVars);
      assertThat(variablesInQuantifiedFormula.values()).containsNoneIn(boundVars);

      // TODO: add collection of bound variables through new visitor implementation and test
      //  failure of the old
    }
  }
}
