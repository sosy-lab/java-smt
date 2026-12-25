// This file is part of JavaSMT,
// an API wrapper for a collection of SMT solvers:
// https://github.com/sosy-lab/java-smt
//
// SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>
//
// SPDX-License-Identifier: Apache-2.0

%{
#include "graph/ChcGraphBuilder.h"
%}
using namespace opensmt;

%ignore golem::ChcGraphBuilder::buildGraph(NormalizedChcSystem const & system);

%extend golem::ChcGraphBuilder {
    %newobject buildGraphFromNormalized();
    golem::ChcDirectedHyperGraph* buildGraphFromNormalized(golem::NormalizedChcSystem const & system) {
        return $self->buildGraph(system).release();
    }
}

%include "graph/ChcGraphBuilder.h"
