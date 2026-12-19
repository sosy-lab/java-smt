// This file is part of JavaSMT,
// an API wrapper for a collection of SMT solvers:
// https://github.com/sosy-lab/java-smt
//
// SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>
//
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// This interface file was copied over from OpenSMT's interface declaration of the
// same file under lib/native/source/opensmt/swig
//

namespace opensmt {
%ignore Arithmetic_t;

%ignore ArithProperty;
%ignore no_arith;

%ignore UFProperty;
%ignore no_uf;

%ignore BVProperty;
%ignore no_bv;

%ignore LogicProperty;

%ignore QFLogicToProperties;
%ignore getLogicFromString(std::string_view name);
%ignore getStringFromLogic(const Logic_t logic);

%ignore LogicFactory::LogicFactory();

%newobject LogicFactory::getInstance(Logic_t);
%newobject LogicFactory::getLAInstance(Logic_t);
%newobject LogicFactory::getLRAInstance();
%newobject LogicFactory::getLIAInstance();

%extend LogicFactory {
  static std::string getVersion() {
    return std::string(VERSION);
  }
 }
}

%include "src/logics/LogicFactory.h"
