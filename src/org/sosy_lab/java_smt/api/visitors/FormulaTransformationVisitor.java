// This file is part of JavaSMT,
// an API wrapper for a collection of SMT solvers:
// https://github.com/sosy-lab/java-smt
//
// SPDX-FileCopyrightText: 2020 Dirk Beyer <https://www.sosy-lab.org>
//
// SPDX-License-Identifier: Apache-2.0

package org.sosy_lab.java_smt.api.visitors;

import java.util.List;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.Formula;
import org.sosy_lab.java_smt.api.FormulaManager;
import org.sosy_lab.java_smt.api.FunctionDeclaration;
import org.sosy_lab.java_smt.api.QuantifiedFormulaManager.Quantifier;

/**
 * Abstract class for formula transformation.
 *
 * @see org.sosy_lab.java_smt.api.FormulaManager#transformRecursively
 */
public abstract class FormulaTransformationVisitor implements FormulaVisitor<Formula> {

  private final FormulaManager fmgr;

  protected FormulaTransformationVisitor(FormulaManager fmgr) {
    this.fmgr = fmgr;
  }

  @Override
  public Formula visitFreeVariable(Formula f, String name) {
    return f;
  }

  @Override
  public Formula visitConstant(Formula f, Object value) {
    return f;
  }

  /**
   * @param f Input function.
   * @param newArgs New arguments <b>after</b> the transformation
   * @param functionDeclaration Function declaration
   * @return Transformed function.
   */
  @Override
  public Formula visitFunction(
      Formula f, List<Formula> newArgs, FunctionDeclaration<?> functionDeclaration) {
    return fmgr.makeApplication(functionDeclaration, newArgs);
  }

  /**
   * Creates a new quantified formula from the given bound variables and the transformed body.
   * Only the body of a quantified formula is modified, while
   * the quantifier and bound variables remain the same. Override this method to transform
   * quantified formulas in a different way, e.g. modifications of the quantifier or bound
   * variables.
   *
   * <p>The formula returned by this method can differ from the visited formula {@code f} in the
   * names of bound variables if the
   * name of the bound variable is already used by a free variable in the body (see {@link
   *  FormulaVisitor#visitQuantifier}), even if the body was not changed.
   * In those cases, the new quantified formula binds the bound variable with a
   * different name. For example, for a formula "forall b'. (b' | b)", where the bound variable b'
   * has the name b in the solver, this method returns "forall b__JAVASMT__RENAMED_0.
   * (b__JAVASMT__RENAMED_0 | b)". Both formulas are equivalent, but not necessarily equal.
   *
   * @param f Quantifier formula.
   * @param quantifier Quantifier type: either {@code FORALL} or {@code EXISTS}.
   * @param boundVariables Variables bound by the quantifier, provided as free variables, see {@link
   *     FormulaVisitor#visitQuantifier}. The list may never be empty.
   * @param transformedBody Quantifier body <b>already transformed</b> by the visitor.
   * @return Transformed AST
   */
  @Override
  public BooleanFormula visitQuantifier(
      BooleanFormula f,
      Quantifier quantifier,
      List<Formula> boundVariables,
      BooleanFormula transformedBody) {
    return fmgr.getQuantifiedFormulaManager()
        .mkQuantifier(quantifier, boundVariables, transformedBody);
  }
}
