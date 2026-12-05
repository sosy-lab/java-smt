// This file is part of JavaSMT,
// an API wrapper for a collection of SMT solvers:
// https://github.com/sosy-lab/java-smt
//
// SPDX-FileCopyrightText: 2020 Dirk Beyer <https://www.sosy-lab.org>
//
// SPDX-License-Identifier: Apache-2.0

package org.sosy_lab.java_smt.api.visitors;

import java.math.BigDecimal;
import java.math.BigInteger;
import java.util.List;
import org.sosy_lab.common.rationals.Rational;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.Formula;
import org.sosy_lab.java_smt.api.FormulaManager;
import org.sosy_lab.java_smt.api.FunctionDeclaration;
import org.sosy_lab.java_smt.api.QuantifiedFormulaManager;
import org.sosy_lab.java_smt.api.QuantifiedFormulaManager.Quantifier;

/**
 * Visitor iterating through entire formula. Use {@link FormulaManager#visit} for visiting formulas.
 *
 * @param <R> Desired return type.
 */
public interface FormulaVisitor<R> {

  /**
   * Visit the given free variable (such as "x", "y" or "z"). This method is called when a variable
   * is visited that is not bound within the visited formula. This includes variables that are bound
   * by an enclosing quantifier, if the body of that quantifier is visited (see the example). The
   * variable can have any sort (both boolean and non-boolean).
   *
   * <p>Example: For the formula <code>b | forall x. exists z. (x &gt; z + y)</code>, the bound
   * variables x and z are provided as free variables in the bodies from {@link #visitQuantifier}.
   * The free variables, i.e., the variables for which this method is called when visiting, and
   * which {@link FormulaManager#extractVariables} returns, are:
   *
   * <ul>
   *   <li>for the whole formula: b, y
   *   <li>for the body of the outer quantifier, <code>exists z. (x &gt; z + y)</code>: x, y
   *   <li>for the body of the inner quantifier, <code>(x &gt; z + y)</code>: x, y, z
   * </ul>
   *
   * <p>Visiting the whole formula recursively also visits the bodies, thus this method is then
   * called for b, x, y, and z.
   *
   * @param f Formula representing the variable.
   * @param name Variable name.
   */
  R visitFreeVariable(Formula f, String name);

  /**
   * Visit a variable bound by a quantifier. The variable can have any sort (both boolean and
   * non-boolean).
   *
   * <p>This method is deprecated because bound variables are no longer explicitly visited. When
   * entering a quantified formula, bound variables are seen as free variables, as documented in
   * {@link #visitQuantifier}. When entering the body of a quantified formula, bound variables are
   * replaced by free variables, and are visited with {@link #visitFreeVariable}.
   *
   * @param f Formula representing the variable.
   * @param deBruijnIdx de-Bruijn index of the bound variable, which can be used to find the
   *     matching quantifier.
   */
  @Deprecated(since = "2025.07, because bound variables are never created or used in the visitor")
  default R visitBoundVariable(Formula f, int deBruijnIdx) {
    throw new UnsupportedOperationException(
        "Bound variables are no longer explicitly visited in JavaSMT. "
            + "Use a combination of 'visitQuantifier' (for the whole quantified formula) and "
            + "'visitFreeVariable' (in the body) instead.");
  }

  /**
   * Visit a constant, such as "true"/"false", a numeric constant like "1" or "1.0", a String
   * constant like 2hello world" or enumeration constant like "Blue".
   *
   * @param f Formula representing the constant.
   * @param value The value of the constant. It is either of type {@link Boolean}, of a subtype of
   *     {@link Number} (mostly a {@link BigInteger}, a {@link BigDecimal}, or a {@link Rational}),
   *     or {@link String}.
   * @return An arbitrary return value that is passed to the caller.
   */
  R visitConstant(Formula f, Object value);

  /**
   * Visit an arbitrary, potentially uninterpreted function. The function can have any sort.
   *
   * @param f Input function.
   * @param args List of arguments
   * @param functionDeclaration Function declaration. Can be given to {@link
   *     FormulaManager#makeApplication} to construct a new instance of the same function with
   *     different arguments.
   */
  R visitFunction(Formula f, List<Formula> args, FunctionDeclaration<?> functionDeclaration);

  /**
   * Visit a quantified formula.
   *
   * <p>The bound variables are provided as free variables, such that they can be used as normal
   * symbols in JavaSMT, and the body is provided with these free variables instead of the bound
   * variables. The list of bound variables may never be empty. An equivalent quantified formula can
   * be created from the provided parts with {@link QuantifiedFormulaManager#mkQuantifier}.
   *
   * <p>We advise on using distinct names for all variables in bodies of quantified formulas and
   * their bound variables. A provided variable usually has the name of the bound variable. However,
   * the name can already be used by a free variable of the same type in the body, or by another
   * provided variable of this quantifier. In this case, the provided variable has the name <code>
   * &lt;name&gt;__JAVASMT__RENAMED_&lt;n&gt;</code> with a number n, such that all provided
   * variables are distinct from each other and from the free variables in the body. Visiting a
   * formula again provides the same variables. This applies to Z3, CVC5, and Bitwuzla. CVC5 does
   * not allow one name for variables of different types, and thus also renames a variable whose
   * name is used with another type. Such formulas exist, because in SMT-LIB2 a bound variable
   * shadows a symbol with the same name (<a
   * href="https://smt-lib.org/papers/smt-lib-reference-v2.7-r2026-09-09.pdf#page=35">SMT-LIB 2.7,
   * Section 3.6.2</a>). For example, parsing <code>(let ((x b)) (forall ((b Bool)) (or b x)))
   * </code> results in such a formula.
   *
   * <p><b>NOTE:</b> Solvers differ in what they provide:
   *
   * <ul>
   *   <li>The order of the variables can differ from the order that was used for creating the
   *       formula, e.g., Z3 provides them in reverse order.
   *   <li>Princess does not store the names of bound variables, thus the variables can have
   *       generated names of the form <code>__JAVASMT__BOUND_VARIABLE_&lt;n&gt;</code> instead of
   *       the names that were used for creating the formula.
   *   <li>Bitwuzla and Princess represent a quantifier over several variables as nested quantifiers
   *       over one variable each, thus this method is called once per variable, with a list of size
   *       one.
   * </ul>
   *
   * @param f Quantifier formula.
   * @param quantifier Quantifier type: either {@code FORALL} or {@code EXISTS}.
   * @param boundVariables Variables bound by the quantifier, provided as free variables (see
   *     above).
   * @param body Body of the quantifier. The body is provided without bound variables, i.e., all
   *     bound variables from this quantifier application are provided as the free variables from
   *     {@code boundVariables}.
   */
  R visitQuantifier(
      BooleanFormula f, Quantifier quantifier, List<Formula> boundVariables, BooleanFormula body);
}
