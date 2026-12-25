// This file is part of JavaSMT,
// an API wrapper for a collection of SMT solvers:
// https://github.com/sosy-lab/java-smt
//
// SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>
//
// SPDX-License-Identifier: Apache-2.0

%module GolemNative

%{
extern int main(int, char **);

#define VERSION "2.9.2"

#include "src/logics/Logic.h"
#include "src/logics/ArithLogic.h"
#include "src/logics/LogicFactory.h"
#include "src/pterms/PTRef.h"
#include "src/symbols/SymRef.h"
#include "src/sorts/SSort.h"
#include "src/minisat/core/XAlloc.h"

using namespace opensmt;
%}

%include <stdint.i>
%include <std_string.i>
%include <std_vector.i>
%include <std_unique_ptr.i>
%include <exception.i>
%include <various.i>

%template(VectorPTRef) std::vector<opensmt::PTRef>;

%apply char **STRING_ARRAY { char *argv[] }

// copied from lib/native/source/opensmt/swig/opensmt.i
%exception {
  try { $action }
  catch(std::exception& e) {
    jclass exceptionType = jenv->FindClass("java/lang/UnsupportedOperationException");
    jenv->ThrowNew(exceptionType, e.what());
    return $null;
  }
  catch(OutOfMemoryException& e) {
    jclass exceptionType = jenv->FindClass("java/lang/OutOfMemoryError");
    jenv->ThrowNew(exceptionType, "");
    return $null;
  }
  catch(...) {
    jclass exceptionType = jenv->FindClass("java/lang/RuntimeException");
    jenv->ThrowNew(exceptionType, "");
    return $null;
  }
}

%include "swig/golem/opensmt-based/PTRef.i"
%include "swig/golem/opensmt-based/SSort.i"
%include "swig/golem/opensmt-based/SymRef.i"
%include "swig/golem/opensmt-based/Logic.i"
%include "swig/golem/opensmt-based/LogicFactory.i"
%include "swig/golem/opensmt-based/ArithLogic.i"

%include "swig/golem/ChcSystem.i"
// %include "swig/golem/Engine.i"
%include "swig/golem/Normalizer.i"
%include "swig/golem/ChcGraphBuilder.i"
//%include "swig/golem/TransformationPipeline.i"
// %include "swig/golem/Witnesses.i"
