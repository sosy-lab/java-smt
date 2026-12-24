// This file is part of JavaSMT,
// an API wrapper for a collection of SMT solvers:
// https://github.com/sosy-lab/java-smt
//
// SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>
//
// SPDX-License-Identifier: Apache-2.0

%{
#include "Normalizer.h"
%}
using namespace opensmt;

namespace golem {
%ignore NormalizedChcSystem::NormalizedChcSystem ();
%ignore NormalizedChcSystem::normalizedSystem;
%ignore NormalizedChcSystem::canonicalPredicateRepresentation;

%ignore Normalizer::Equality;
%ignore Normalizer::normalize;
%ignore Normalizer::getNormalizingEqualities;

%extend NormalizedChcSystem {
    ChcSystem* getSystem() {
        return $self->normalizedSystem.get();
    }
}

%extend Normalizer {
    %newobject Normalizer::normalizedSystem();
    NormalizedChcSystem* normalizeSystem(ChcSystem const & system) {
        return new golem::NormalizedChcSystem($self->normalize(system));
    }
}
}

// %include does not work since 'auto const & getNormalizingEqualities()' cannot be handled by SWIG
// Only '%ignore' does not work
// Temporary fix for "Normalizer.h", but might/is not be ideal
// It is (currently) the only public 'auto' declaration in "Normalizer.h"
// TODO: Figure out cleaner solution
#define auto Equalities
%include "Normalizer.h"
#undef auto
