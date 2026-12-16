<!--
This file is part of JavaSMT,
an API wrapper for a collection of SMT solvers:
https://github.com/sosy-lab/java-smt

SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>

SPDX-License-Identifier: Apache-2.0
-->

### Golem JNI bindings

This directory builds [Golem](https://github.com/usi-verification-and-security/golem) as a shared library for use from Java via SWIG-generated JNI bindings.
Only Golem's `main` function is wrapped.

#### Contents

| File                 | Purpose                                                                |
|----------------------|------------------------------------------------------------------------|
| `build.sh`           | Clones Golem at the pinned commit and builds `libgolemjni.so`          |
| `CMakeLists.txt`     | Links Golem and the wrapper into one shared library (`libgolemjni.so`) |
| `swig/golem_wrap.i`  | SWIG interface file                                                    |
| `golem_wrap.cpp`     | Native (C++) method implementations (`swig` generated)                 |
| `src/.../api/`       | Java proxy classes (`swig` generated)                                  |

Not checked in: `build/`, the build library (`libgolemjni.so`), SWIG generated files

#### Dependencies

- OS: Ubuntu 24.04.5 LTS; x64
- [Golem](https://github.com/usi-verification-and-security/golem): version 0.10; commit: `058f941709c7d0c7adf16548e2657ca1fe3becc2`
- [OpenSMT](https://github.com/usi-verification-and-security/opensmt/): `2.9.2`
- [SWIG](https://github.com/swig/swig): `4.2.0`

#### Build and JNI generation
Run the script:

    ./build.sh

It first generates the JNIs via the swig configuration. Then it clones Golem at the pinned commit into 
`build/golem-src`, runs CMake on the `CMakeLists.txt`, which builds the Golem sources together with the generated 
JNI wrapper and links them into `libgolemjni.so`.

#### Basic test
After running `build.sh`, check that the JNI bindings work by compiling a small class that calls `GolemNative.main(...)` 
against `src/`, run it with `-Djava.library.path="$PWD"`, and pass a SMTLIB2-compatible input file.

CMake downloads OpenSMT 2.9.2 automatically and builds it as part of `./build.sh`.

TODO: Add description for 'ant build-golem-jni/build' and 'ant golem-test'

For example: 
```Java
String[] argv = {"golem", "--print-witness", "path/to/example.smt2"};
int result = GolemNative.main(argv.length, argv);
```
On success Golem prints its result (`sat/unsat`, plus a witness if requested via `--print-witness`)
and `main` returns Golem's exit code (`0` on success).

**All commands are run from within this directory.**