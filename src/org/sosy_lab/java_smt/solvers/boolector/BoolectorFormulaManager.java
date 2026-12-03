// This file is part of JavaSMT,
// an API wrapper for a collection of SMT solvers:
// https://github.com/sosy-lab/java-smt
//
// SPDX-FileCopyrightText: 2020 Dirk Beyer <https://www.sosy-lab.org>
//
// SPDX-License-Identifier: Apache-2.0

package org.sosy_lab.java_smt.solvers.boolector;

import java.util.List;
import org.sosy_lab.java_smt.api.Formula;
import org.sosy_lab.java_smt.basicimpl.AbstractFormulaManager;

final class BoolectorFormulaManager extends AbstractFormulaManager<Long, Long, Long, Long> {

  BoolectorFormulaManager(
      BoolectorFormulaCreator pFormulaCreator,
      BoolectorUFManager pFunctionManager,
      BoolectorBooleanFormulaManager pBooleanManager,
      BoolectorBitvectorFormulaManager pBitvectorManager,
      BoolectorArrayFormulaManager pArrayManager) {
    super(
        pFormulaCreator,
        pFunctionManager,
        pBooleanManager,
        null,
        null,
        pBitvectorManager,
        null,
        null,
        pArrayManager,
        null,
        null,
        null);
  }

  @Override
  protected Long equalImpl(Long pArg1, Long pArgs) {
    return BtorJNI.boolector_eq(getEnvironment(), pArg1, pArgs);
  }

  @Override
  protected List<Long> parseAllImpl(String pSmtScript) throws IllegalArgumentException {
    throw new UnsupportedOperationException(API_METHOD_NOT_IMPLEMENTED);
  }

  @Override
  public String dumpFormulaImpl(Long pT) {
    // Boolector dumps the formula as assertion, including the declarations of all used symbols.
    // Additional commands like set-logic, check-sat, and exit are removed later.
    //
    // TODO The symbol names in the dump can differ from the names used in JavaSMT:
    // Boolector adds the prefix "BTOR_<n>@" to each symbol that is declared after a push or pop,
    // where <n> is the number of push and pop operations so far (see mk_unique_symbol in
    // boolector.c). As <n> never decreases, this also applies to symbols that are declared on
    // level 0 after a prover was closed. The prefix is part of the symbol in Boolector and is thus
    // dumped as well. Boolector uses this prefix to allow re-declaring a symbol after a pop, which
    // JavaSMT never does (see BoolectorFormulaCreator). We could avoid the prefix by setting the
    // symbol directly when creating variables, UFs, and arrays.
    //
    // TODO Boolector has no Boolean sort: Boolean symbols are declared as (_ BitVec 1) and Boolean
    // operators are dumped as bit-vector operators, e.g., "or" as "bvnot" and "bvand".
    // Thus, the dump is not parsed into the same formula by other solvers.
    return BtorJNI.boolector_help_dump_assertion_smt2(getEnvironment(), pT);
  }

  static long getBtorTerm(Formula pT) {
    return ((BoolectorFormula) pT).getTerm();
  }
}
