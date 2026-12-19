// This file is part of JavaSMT,
// an API wrapper for a collection of SMT solvers:
// https://github.com/sosy-lab/java-smt
//
// SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>
//
// SPDX-License-Identifier: Apache-2.0 OR MIT

%{
#include "ChcSystem.h"
%}
using namespace opensmt;
%include "ChcSystem.h"

%template(VectorUninterpretedPredicate) std::vector<golem::UninterpretedPredicate>;
%template(VectorChClause) std::vector<golem::ChClause>;