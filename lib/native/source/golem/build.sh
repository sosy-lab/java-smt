#!/usr/bin/env bash
#
# This file is part of JavaSMT,
# an API wrapper for a collection of SMT solvers:
# https://github.com/sosy-lab/java-smt
#
# SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>
#
# SPDX-License-Identifier: Apache-2.0
#

set -e

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$HERE"

GOLEM_REPO=https://github.com/usi-verification-and-security/golem.git
GOLEM_COMMIT=058f941709c7d0c7adf16548e2657ca1fe3becc2 #latest commit for 0.10 release tag; 11.12.2026
SRC="$HERE/build/golem-src"

rm -rf "$HERE/src/org/sosy_lab/java_smt/solvers/golem/api/*.java"

mkdir -p "$HERE/build"
[ -d "$SRC/.git" ] || git clone "$GOLEM_REPO" "$SRC"
git -C "$SRC" fetch origin
git -C "$SRC" reset --hard "$GOLEM_COMMIT"

cmake -S "$HERE" -B "$HERE/build/cmake" -DCMAKE_BUILD_TYPE=Release -DGOLEM_SRC="$SRC"

swig -c++ -java -package org.sosy_lab.java_smt.solvers.golem.api \
  -outdir "$HERE/src/org/sosy_lab/java_smt/solvers/golem/api" \
  -o "$HERE/golem_wrap.cpp" \
  -DOPENSMT_LOCAL_BUILD \
  -I"$HERE/build/cmake/_deps/opensmt-src" \
  -I"$HERE/build/cmake/_deps/opensmt-src/src" \
  -I"$HERE/build/golem-src/src" \
  "$HERE/swig/golem.i"

cmake --build "$HERE/build/cmake" -j"$(nproc)"

cp "$HERE/build/cmake/libgolemjni.so" "$HERE/"