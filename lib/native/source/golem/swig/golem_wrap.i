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
%}

%include <std_string.i>
%include <exception.i>
%include <various.i>

%apply char **STRING_ARRAY { char *argv[] }

int main(int argc, char *argv[]);