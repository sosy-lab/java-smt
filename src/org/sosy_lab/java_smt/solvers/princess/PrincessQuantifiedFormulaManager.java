// This file is part of JavaSMT,
// an API wrapper for a collection of SMT solvers:
// https://github.com/sosy-lab/java-smt
//
// SPDX-FileCopyrightText: 2020 Dirk Beyer <https://www.sosy-lab.org>
//
// SPDX-License-Identifier: Apache-2.0

package org.sosy_lab.java_smt.solvers.princess;

import static com.google.common.base.Preconditions.checkArgument;
import static scala.collection.JavaConverters.asScala;

import ap.parser.IAtom;
import ap.parser.IConstant;
import ap.parser.IExpression;
import ap.parser.IFormula;
import ap.parser.PredicateSubstVisitor;
import ap.terfor.ConstantTerm;
import ap.terfor.conjunctions.Quantifier.ALL$;
import ap.terfor.conjunctions.Quantifier.EX$;
import ap.types.Sort;
import ap.types.Sort.MultipleValueBool$;
import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.util.List;
import org.sosy_lab.java_smt.api.SolverException;
import org.sosy_lab.java_smt.basicimpl.AbstractQuantifiedFormulaManager;

class PrincessQuantifiedFormulaManager
    extends AbstractQuantifiedFormulaManager<
        IExpression, Sort, PrincessEnvironment, PrincessFunctionDeclaration> {

  private final PrincessEnvironment env;
  private final PrincessFormulaCreator creator;

  PrincessQuantifiedFormulaManager(PrincessFormulaCreator pCreator) {
    super(pCreator);
    creator = pCreator;
    env = getFormulaCreator().getEnv();
  }

  @Override
  public IExpression mkQuantifier(Quantifier q, List<IExpression> vars, IExpression body) {
    checkArgument(!vars.isEmpty(), "Missing variables for quantifier '%s' and body '%s'.", q, body);

    checkArgument(body instanceof IFormula);
    ap.terfor.conjunctions.Quantifier pq = (q == Quantifier.FORALL) ? ALL$.MODULE$ : EX$.MODULE$;

    // We bind the variables one after the other (the first variable is the innermost one, as in
    // IExpression.quanConsts for several variables), and remember the name of each bound variable
    // for the visitor, because Princess uses de-Bruijn indices and does not keep the names.
    IFormula quantified = (IFormula) body;
    for (IExpression var : vars) {
      final ConstantTerm boundConstant;
      if (var instanceof IConstant constant) {
        boundConstant = constant.c();
      } else if (var instanceof IAtom atom && atom.pred().arity() == 0) {
        // Princess quantifiers only bind terms, but our Boolean variables are nullary predicates
        // (IAtom). As Princess' own SMT-LIB parser does, we bind a fresh constant c of sort
        // MultipleValueBool (0 is true, every other value is false) for the Boolean variable b
        // and replace b with (c = 0) in the body. We replace b directly before binding it,
        // such that the visitor finds the same formulas when it reverts this step by step.
        boundConstant = MultipleValueBool$.MODULE$.newConstant(atom.pred().name());
        quantified =
            PredicateSubstVisitor.apply(
                quantified,
                asScala(
                    ImmutableMap.of(
                        atom.pred(),
                        MultipleValueBool$.MODULE$.isTrue(new IConstant(boundConstant)))));
      } else {
        throw new IllegalArgumentException(
            String.format("Cannot quantify over '%s', as it is not a variable.", var));
      }
      quantified = IExpression.quanConsts(pq, asScala(ImmutableList.of(boundConstant)), quantified);
      creator.registerBoundVariableName(quantified, boundConstant.name());
    }
    return quantified;
  }

  @Override
  protected IExpression eliminateQuantifiers(IExpression formula)
      throws SolverException, InterruptedException {
    checkArgument(formula instanceof IFormula);
    return env.elimQuantifiers((IFormula) formula);
  }
}
