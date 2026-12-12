/*
 * This file is part of JavaSMT,
 * an API wrapper for a collection of SMT solvers:
 * https://github.com/sosy-lab/java-smt
 *
 * SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>
 *
 * SPDX-License-Identifier: Apache-2.0
 */

package org.sosy_lab.java_smt.solvers.princess.eldarica;

import static com.google.common.base.Preconditions.checkArgument;

import ap.parser.CollectingVisitor;
import ap.parser.ContainsSymbol;
import ap.parser.EquivExpander;
import ap.parser.IAtom;
import ap.parser.IBinJunctor;
import ap.parser.IBoolLit;
import ap.parser.IConstant;
import ap.parser.IExpression;
import ap.parser.IExpression$;
import ap.parser.IFormula;
import ap.parser.IFunApp;
import ap.parser.IFunction;
import ap.parser.IIntFormula;
import ap.parser.IIntRelation;
import ap.parser.INot;
import ap.parser.ISortedQuantified;
import ap.parser.ITerm;
import ap.parser.LineariseVisitor;
import ap.parser.PartialEvaluator;
import ap.parser.Transform2NNF;
import ap.parser.Transform2Prenex;
import ap.terfor.conjunctions.Quantifier;
import ap.terfor.conjunctions.Quantifier.ALL$;
import ap.terfor.preds.Predicate;
import ap.theories.TheoryRegistry;
import ap.types.MonoSortedIFunction;
import ap.types.MonoSortedPredicate$;
import ap.types.Sort;
import ap.types.Sort.MultipleValueBool$;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import lazabs.horn.bottomup.HornClauses;
import lazabs.horn.bottomup.HornClauses.Clause;
import lazabs.horn.parser.HornReader;
import org.checkerframework.checker.nullness.qual.Nullable;
import scala.collection.immutable.Seq;
import scala.jdk.javaapi.CollectionConverters;
import scala.runtime.BoxedUnit;

/**
 * Splits arbitrary Princess formulas into the constrained Horn clauses that Eldarica expects.
 *
 * <p>Eldarica works directly on Princess formulas, so no translation of terms is necessary. The
 * only task is to bring a formula into the shape <code>head :- body, constraint</code>, i.e., to
 * identify the positive and negative occurrences of uninterpreted predicates. This follows the
 * steps of the SMT-LIB frontend of Eldarica (<code>lazabs.horn.parser.SMTHornReader</code>).
 */
public final class PrincessHornClausifier {

  private static final IAtom FALSE = new IAtom(HornClauses.FALSE(), emptySeq());

  /**
   * JavaSMT represents uninterpreted functions with Boolean result as functions in Princess,
   * Eldarica requires predicates. The same function always needs to be mapped to the same
   * predicate. Functions and predicates of Princess are compared by identity.
   */
  // TODO Declare uninterpreted functions with Boolean result as predicates in Princess directly
  //  (PrincessEnvironment#declareFun), such that this mapping becomes unnecessary.
  private final Map<IFunction, Predicate> predicates = new HashMap<>();

  private final PredicateIntroducer predicateIntroducer = new PredicateIntroducer();

  /** Counter for the constants that replace universally quantified variables. */
  private int freshConstants = 0;

  /**
   * Convert the given formula into an equivalent list of Horn clauses.
   *
   * @throws IllegalArgumentException if the formula is not a conjunction of Horn clauses
   */
  public List<Clause> toClauses(IFormula input) {
    IFormula formula = (IFormula) predicateIntroducer.visit(input, BoxedUnit.UNIT);
    checkArgument(
        !ContainsSymbol.apply(formula, PrincessHornClausifier::isUninterpretedFunctionApplication),
        "Uninterpreted functions with a non-Boolean result are not supported in Horn clauses: %s",
        input);
    // remove equivalences, if-then-else, and epsilon terms
    formula = EquivExpander.apply(PartialEvaluator.apply(formula));
    formula = Transform2NNF.apply(formula);

    List<Clause> clauses = new ArrayList<>();
    for (IFormula conjunct : asJava(LineariseVisitor.apply(formula, IBinJunctor.And()))) {
      IFormula ground = instantiateUniversalQuantifiers(conjunct);
      // All remaining quantifiers are part of the constraints, which need to be free of predicates.
      checkArgument(
          !HornReader.PredUnderQuantifierVisitor$.MODULE$.apply(ground),
          "Formula is not a Horn clause, it has a predicate below a quantifier: %s",
          conjunct);
      for (IFormula disjunction : partialCnf(ground)) {
        Clause clause = toClause(disjunction);
        if (clause != null) {
          clauses.add(clause);
        }
      }
    }
    return clauses;
  }

  /**
   * Remove all universal quantifiers and replace their variables by fresh constants. Constants in
   * clauses are implicitly universally quantified in Eldarica.
   */
  private IFormula instantiateUniversalQuantifiers(IFormula formula) {
    IFormula matrix =
        Transform2Prenex.apply(formula, CollectionConverters.asScala(Set.of(universal())).toSet());

    // The variable with index 0 belongs to the innermost quantifier.
    List<ITerm> constants = new ArrayList<>();
    while (matrix instanceof ISortedQuantified quantified
        && quantified.quan().equals(universal())) {
      Sort sort = quantified.sort();
      constants.add(0, new IConstant(sort.newConstant("V" + freshConstants++)));
      matrix = quantified.subformula();
    }
    if (constants.isEmpty()) {
      return matrix;
    }
    return IExpression$.MODULE$.subst(
        matrix, CollectionConverters.asScala(constants).toList(), 0);
  }

  /**
   * Convert a formula in negation normal form into conjunctive normal form, but only as far as
   * necessary to isolate the uninterpreted predicates.
   */
  private static List<IFormula> partialCnf(IFormula formula) {
    try {
      return asJava(HornReader.PartialCNFConverter$.MODULE$.apply(formula));
    } catch (Exception e) {
      // Eldarica throws a plain Exception if a predicate occurs for example below a quantifier.
      throw new IllegalArgumentException("Formula is not a Horn clause: " + formula, e);
    }
  }

  /**
   * Convert a disjunction of literals into a clause.
   *
   * @return the clause, or <code>null</code> if the clause is trivially satisfied
   */
  private static @Nullable Clause toClause(IFormula disjunction) {
    IAtom head = null;
    List<IAtom> body = new ArrayList<>();
    IFormula constraint = new IBoolLit(true);

    for (IFormula literal : asJava(LineariseVisitor.apply(disjunction, IBinJunctor.Or()))) {
      if (literal instanceof INot not
          && not.subformula() instanceof IAtom atom
          && isUninterpreted(atom)) {
        body.add(atom);
      } else if (literal instanceof IAtom atom && isUninterpreted(atom)) {
        if (head != null) {
          throw new IllegalArgumentException(
              String.format(
                  "Formula is not a Horn clause, it has the positive literals %s and %s: %s",
                  head, atom, disjunction));
        }
        head = atom;
      } else {
        constraint = constraint.andSimplify(literal.notSimplify());
      }
    }

    if (constraint.isFalse()) {
      return null;
    }
    return new Clause(
        head == null ? FALSE : head, CollectionConverters.asScala(body).toList(), constraint);
  }

  private static boolean isUninterpretedFunctionApplication(IExpression expr) {
    return expr instanceof IFunApp app && TheoryRegistry.lookupSymbol(app.fun()).isEmpty();
  }

  private static boolean isUninterpreted(IAtom atom) {
    return TheoryRegistry.lookupSymbol(atom.pred()).isEmpty();
  }

  private Predicate toPredicate(MonoSortedIFunction function) {
    return predicates.computeIfAbsent(
        function, f -> MonoSortedPredicate$.MODULE$.apply(function.name(), function.argSorts()));
  }

  /** Princess uses the sort MultipleValueBool for the result of functions from its parser. */
  private static boolean isBooleanSort(Sort sort) {
    return sort.equals(Sort.Bool()) || sort instanceof MultipleValueBool$;
  }

  private static Quantifier universal() {
    return ALL$.MODULE$;
  }

  private static <T> List<T> asJava(scala.collection.Seq<T> seq) {
    return CollectionConverters.asJava(seq);
  }

  @SuppressWarnings("unchecked")
  private static Seq<ITerm> emptySeq() {
    return (Seq<ITerm>) scala.collection.immutable.Seq$.MODULE$.empty();
  }

  /** Replaces applications of Boolean functions {@code f(x) = 0} by atoms {@code f(x)}. */
  private final class PredicateIntroducer extends CollectingVisitor<BoxedUnit, IExpression> {

    @Override
    public IExpression postVisit(IExpression expr, BoxedUnit arg, Seq<IExpression> subres) {
      IExpression updated = expr.update(subres);
      if (updated instanceof IIntFormula formula
          && formula.rel().equals(IIntRelation.EqZero())
          && formula.t() instanceof IFunApp app
          && app.fun() instanceof MonoSortedIFunction function
          && isBooleanSort(function.resSort())) {
        return new IAtom(toPredicate(function), app.args());
      }
      return updated;
    }
  }
}
