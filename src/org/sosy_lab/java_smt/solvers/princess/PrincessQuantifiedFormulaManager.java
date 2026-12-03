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
import ap.terfor.preds.Predicate;
import ap.types.Sort;
import ap.types.Sort.MultipleValueBool$;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.sosy_lab.java_smt.api.SolverException;
import org.sosy_lab.java_smt.basicimpl.AbstractQuantifiedFormulaManager;
import org.sosy_lab.java_smt.basicimpl.FormulaCreator;

class PrincessQuantifiedFormulaManager
    extends AbstractQuantifiedFormulaManager<
        IExpression, Sort, PrincessEnvironment, PrincessFunctionDeclaration> {

  private final PrincessEnvironment env;

  PrincessQuantifiedFormulaManager(
      FormulaCreator<IExpression, Sort, PrincessEnvironment, PrincessFunctionDeclaration>
          pCreator) {
    super(pCreator);
    env = getFormulaCreator().getEnv();
  }

  @Override
  public IExpression mkQuantifier(Quantifier q, List<IExpression> vars, IExpression body) {
    checkArgument(!vars.isEmpty(), "Missing variables for quantifier '%s' and body '%s'.", q, body);

    checkArgument(body instanceof IFormula);
    ap.terfor.conjunctions.Quantifier pq = (q == Quantifier.FORALL) ? ALL$.MODULE$ : EX$.MODULE$;

    // Princess quantifiers only bind terms, but our Boolean variables are nullary predicates
    // (IAtom). As Princess' own SMT-LIB parser does, we bind a fresh constant c of sort
    // MultipleValueBool (0 is true, every other value is false) for each Boolean variable b
    // and replace b with (c = 0) in the body.
    List<ConstantTerm> boundConstants = new ArrayList<>();
    Map<Predicate, IFormula> booleanSubstitution = new LinkedHashMap<>();
    for (IExpression var : vars) {
      if (var instanceof IConstant constant) {
        boundConstants.add(constant.c());
      } else if (var instanceof IAtom atom && atom.args().isEmpty()) {
        ConstantTerm constant = MultipleValueBool$.MODULE$.newConstant(atom.pred().name());
        boundConstants.add(constant);
        booleanSubstitution.put(
            atom.pred(), MultipleValueBool$.MODULE$.isTrue(new IConstant(constant)));
      } else {
        throw new IllegalArgumentException(
            String.format("Cannot quantify over '%s', as it is not a variable.", var));
      }
    }

    IFormula substitutedBody = (IFormula) body;
    if (!booleanSubstitution.isEmpty()) {
      substitutedBody = PredicateSubstVisitor.apply(substitutedBody, asScala(booleanSubstitution));
    }
    return IExpression.quanConsts(pq, asScala(boundConstants), substitutedBody);
  }

  @Override
  protected IExpression eliminateQuantifiers(IExpression formula)
      throws SolverException, InterruptedException {
    checkArgument(formula instanceof IFormula);
    return env.elimQuantifiers((IFormula) formula);
  }
}
