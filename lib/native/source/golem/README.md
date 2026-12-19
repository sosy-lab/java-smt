<!--
This file is part of JavaSMT,
an API wrapper for a collection of SMT solvers:
https://github.com/sosy-lab/java-smt

SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>

SPDX-License-Identifier: Apache-2.0
-->

### Golem JNI bindings

> **Disclaimer:** Everything described in this README is a work in progress. Information may not be up-to-date with the newest commit.

This directory builds [Golem](https://github.com/usi-verification-and-security/golem) as a shared library for use from Java via SWIG-generated JNI bindings.

`swig/golem_wrap.i` is a temporary wrapper for Golem's `main` function only, planned to be superseded by 
`swig/golem.i`

#### Contents

Some content files/directories are checked in, some are only generated after running the below-mentioned commands.

| File(s)                                | Purpose                                                                |
|----------------------------------------|------------------------------------------------------------------------|
| `build.sh`                             | Clones Golem at the pinned commit and builds `libgolemjni.so`          |
| `CMakeLists.txt`                       | Links Golem and the wrapper into one shared library (`libgolemjni.so`) |
| `swig/golem_wrap.i` and `swig/golem.i` | SWIG interface files                                                   |
| `golem_wrap.cpp`                       | Native (C++) method implementations (`swig` generated)                 |
| `src/.../api/*`                        | Java proxy classes (`swig` generated)                                  |

Not checked in: `build/...`, the build library (`libgolemjni.so`), SWIG generated files

#### Dependencies

- OS: Ubuntu 24.04.5 LTS; x64
- [Golem](https://github.com/usi-verification-and-security/golem): version 0.10; commit: `058f941709c7d0c7adf16548e2657ca1fe3becc2`
- [OpenSMT](https://github.com/usi-verification-and-security/opensmt/)*: `2.9.2`
- [SWIG](https://github.com/swig/swig): `4.2.0`

*OpenSMT is bundled in, due to being fetched by Golem's build process

#### Build and JNI generation
Run the script `build.sh`. It first generates the JNI bindings via SWIG. Then it clones Golem at the 
pinned commit into `build/golem-src`, runs CMake on the `CMakeLists.txt`, which builds the Golem sources together with the 
generated JNI wrapper and links them into `libgolemjni.so`.

Use `ant build` to fully build JavaSMT with the necessary JNI bindings for Golem's "API".

Without the generated and built JNIs, the below-mentioned tests will not compile.

#### Tests
Current tests are defined in `GolemNativeTests` under `../src/.../solvers/opensmt`.

Run the tests using `ant golem-test`.