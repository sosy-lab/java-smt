<!--
This file is part of JavaSMT,
an API wrapper for a collection of SMT solvers:
https://github.com/sosy-lab/java-smt

SPDX-FileCopyrightText: 2021 Dirk Beyer <https://www.sosy-lab.org>

SPDX-License-Identifier: Apache-2.0
-->

# Release JavaSMT or Solver Binaries to Ivy

Please read the hints on release in the [developer documentation](Developers.md) first.

## Releasing JavaSMT

If you have write permission to the [Ivy Repository][] you can perform the release as follows:

 - Symlink the `repository` folder in the JavaSMT to the root of the SVN checkout of the Ivy repository.
 - Run the `publish` ANT task and inspect the files for correctness and completeness!
 - Manually perform the commit in SVN.


## Releasing Solvers

Before actually releasing a new version of a solver into the public world,
make sure, it is tested sufficiently.
This is one of the most critical steps in JavaSMT development.


### Publishing Princess, Ostrich, and SMTInterpol

By default, Java-based solvers are copied over from Maven Central.
Start with a clean and up-to-date SVN checkout of the [Ivy Repository](https://svn.sosy-lab.org/software/ivy)
(`svn update`, and `svn status` shows no changes).
Only Java and Ant are needed, a Docker environment is not necessary.
Please execute the following in the root directory of the checkout.

Update Princess and Ostrich together, because each Ostrich release depends on a specific Princess version:
```bash
ant install -Dorganisation=io.github.uuverifiers -Dmodule=princess_2.13 -Drevision=????-??-??
ant install -Dorganisation=io.github.uuverifiers -Dmodule=ostrich_2.13 -Drevision=?.?
```
New releases of SMTInterpol are usually installed by the script `auto-update-from-maven.sh`
in the Ivy repository. Manually, use:
```bash
ant install -Dorganisation=de.uni-freiburg.informatik.ultimate -Dmodule=smtinterpol -Drevision=?.?-???-g???????
```

`ant install` also copies all transitive dependencies (e.g., new versions of `scala-library`),
and it rewrites the Ivy files of dependencies that already exist in the repository.
Revert these rewrites and add all new files, including new transitive dependencies,
because JavaSMT resolves its dependencies only from our Ivy repository:
```bash
svn revert -R repository
svn add $(svn status repository | awk '/^\?/ {print $2}')
```
Then add an entry with the current date and the executed `ant install` commands
at the top of `Libraries.txt`, and commit it together with the new files:
```bash
svn commit Libraries.txt repository -m "publish version ????-??-?? of Princess and ?.? of Ostrich"
```
Finally, update the revisions in `lib/ivy.xml` of JavaSMT
(for both the Ivy release and the Maven release of JavaSMT).

Potentially outdated:
For manually uploading a Java-based solver to the [Ivy Repository][],
there are scripts for publishing available at the root of the [Ivy Repository](https://svn.sosy-lab.org/software/ivy).


### Publishing Z3

We prefer to use the official Z3 binaries,
please build from source only if necessary (e.g., in case of an important bugfix).

### From official binaries (for Linux, Windows, and OSX)

To publish an official release of Z3, execute the following command in the JavaSMT directory,
where `$Z3_VERSION` is the version number of the [release](https://github.com/Z3Prover/z3/releases):
```bash
ant publish-z3 -Dz3.version=$Z3_VERSION
```
Example:
```bash
ant publish-z3 -Dz3.version=5.4.1
```
This downloads the **Linux**, **Windows**, and **OSX** binary (for both, x64 and ARM64 architecture)
and the sources (for JavaDoc) into the directory `downloads/z3/$Z3_VERSION`, unpacks them,
and prepares the Java sources of the bindings.
To only download and prepare the files, use the target `download-z3` instead of `publish-z3`.
You can run this on an arbitrary system, as we only prepare
Java sources and JavaDoc for the bindings, but do not compile any native library.
This only depends on a Python3 environment and Java 17 or later.
For simple usage, we provide a Docker definition/environment under `/docker`, in which the command can be run.
Finally, follow the instructions shown in the message at the end.

Alternatively, you can provide the unpacked files manually
(e.g., the output of `download-z3` with some replaced binaries).
The directory structure needs to look like this:
```
z3/                                 // <-- parent directory
 |-- z3-5.4.1-arm64-glibc-2.38/     // <-- unpacked release artifact
 |-- z3-5.4.1-arm64-osx-13.3/
 |-- z3-5.4.1-arm64-win/
 |-- z3-5.4.1-x64-glibc-2.39/
 |-- z3-5.4.1-x64-osx-13.3/
 |-- z3-5.4.1-x64-win/
 |-- z3-z3-5.4.1/                   // <-- sources directory used as 'z3.path'
```
Then execute the following command in the JavaSMT directory,
where `$Z3_DIR` is the path of the sources directory:
```bash
ant publish-z3 -Dz3.path=$Z3_DIR -Dz3.version=$Z3_VERSION
```


#### Optional (from source for Linux target with older GLIBC)

This step is for the following use case:
Newer releases of Z3 depend on newer versions of GLIBC (>=v2.35),
so we want to compile the Linux release on our own and then combine it with the provided libraries for Windows and macOS.
We follow the steps from above, download and unpack the given zip archives for all platforms, except the Linux release (where the GLIBC is too new).
For simple usage, we provide a Docker definition/environment under `/docker` (based on Ubuntu 18.04 with GLIBC 2.27),
in which the following build command can be run in the unpacked source directory:
```bash
python3 scripts/mk_make.py --java && cd build && make -j 2
```
Afterward, copy the native libraries for Linux (`libz3.so` and `libz3java.so`) from the directory 
`./build` into `./bin` (if needed, adjust the directory to match the x64 or arm64 path for Linux).
Then perform as written above with adding the additional pre-compiled binaries for other operating systems,
and publish the directory `./bin` with an ant command like the one from above:
```bash
ant publish-z3 -Dz3.path=$Z3_DIR -Dz3.version=$Z3_VERSION-glibc_2.27
```


### Publishing Z3 v4.5.0 (aka LegacyZ3)

The legacy version of Z3 (v4.5.0) is still integrated,
because it provides support for Craig interpolation in Z3.
This feature was removed in some later version of Z3.

For publishing the legacy version of Z3 (v4.5.0),
please follow the instructions in the `lib/native/source/z3-4.5.0/README.md` file,
which explains how to patch the original Z3 v4.5.0 source code
so that the Java package names include the string `legacy`.
This is necessary to avoid conflicts with later versions of Z3.

These steps can be performed in a Docker environment based on Ubuntu 18.04,
which is provided under `/docker` in the JavaSMT repository.
After building the patched Z3 v4.5.0 version,
you can publish it with the following command in the JavaSMT directory:
```bash
ant publish-z3-legacy -Dz3.path=<Z3_PATH> -Dz3.customRev=<VERSION>
```

Example:
```bash
ant publish-z3-legacy -Dz3.path=../solvers/z3/z3 -Dz3.customRev=4.5.0
```

### Publishing CVC4

We use the Docker image with Ubuntu 18.04 for publishing CVC4.
Please manually add two additional dependencies before running the build script:

```bash
pip3 install toml
apt-get install antlr3 libantlr3c-dev
```

Then run the build script to publish the bindings:

```bash
ant publish-cvc4 -Dcvc4.path=/workspace/CVC4-archived -Dcvc4.customRev=1.8.1
```

### Publishing CVC5

We prefer to use the official CVC5 binaries, please build from source only if necessary (e.g., in
case of an important bugfix). The binaries can be fetched and repackaged fully automatically.
CVC5 provides releases on GitHub (https://github.com/cvc5/cvc5/releases) for multiple platforms,
including Linux, Windows, and macOS (x64 and arm64). 
The releases on GitHub include versioned releases and also daily builds for the last two days.
Additionally, CVC5 publishes the Java bindings of its versioned releases
on Maven Central (https://repo1.maven.org/maven2/io/github/cvc5/cvc5/).
Our build-script downloads the artifacts of a release, extracts the native libraries and Java bindings,
and publishes them for JavaSMT.

For an official release, the files are taken from Maven Central:
the Java bindings, the native libraries for all platforms, the sources, and the Javadoc.
The Javadoc on Maven Central is generated with Java 21.
This should not be a problem for JavaSMT with Java 17, because the documentation is only read and not executed,
and IDEs prefer the sources, which we publish as well.
The files on Maven Central do not contain the license files of CVC5 (`AUTHORS`, `COPYING`, `licenses/`),
in contrast to the Java bindings of the releases on GitHub.
The script therefore additionally downloads the Java bindings of the release from GitHub
(`cvc5-Linux-arm64-java-api.jar`) and adds the license files from there to the JAR with the Java bindings,
and `COPYING` (as `META-INF/COPYING`) to the JARs with sources and Javadoc.
The native libraries are published unmodified.
TODO: For newer releases, check whether the JARs on Maven Central contain the license files of CVC5,
and then remove this step from the script.
The script fails for duplicate files if they appear at the paths that we add.
License files at other paths (e.g., `META-INF/LICENSE`) are not detected, so please check the JARs manually.
See: https://github.com/cvc5/cvc5/discussions/13354.

For a daily build, the Java bindings and native libraries are taken from GitHub,
and the sources and the Javadoc are built from the Git repository of CVC5.
The script removes the bundled native library from the JAR with the Java bindings.

Whenever the script rebuilds a JAR of CVC5 (for official releases and for daily builds),
it keeps the manifest at the beginning of the JAR, such that tools that read a JAR as stream find it.

The script requires exactly one of the following two options:
- `-Dcvc5.releaseTag=cvc5-X.Y.Z` for an official release with version `X.Y.Z`,
  where the value is the tag of the release on [GitHub](https://github.com/cvc5/cvc5/releases)
  and version `X.Y.Z` needs to be available on Maven Central.
- `-Dcvc5.dailyReleaseTag=YYYY-MM-DD-HASH` for a daily build,
  where the value must match one of the builds listed
  under the tag [latest](https://github.com/cvc5/cvc5/releases/tag/latest) on GitHub.

The version for the published files is derived from the given option, i.e., `X.Y.Z` or `YYYY-MM-DD-HASH`.
The option `-Dcvc5.version` must not be set.

The optional option `-Dcvc5.versionSuffix=SUFFIX` appends a suffix to the version for the published files,
e.g., `-Dcvc5.versionSuffix=-dev0` results in the version `X.Y.Z-dev0`.
This allows us to publish the same version of CVC5 several times, e.g., after changes in our packaging.
The suffix has no influence on which files of CVC5 are downloaded.

To publish an official release of CVC5, execute the following command in the JavaSMT directory:
```bash
ant publish-cvc5 -Dcvc5.releaseTag=cvc5-1.5.0
```

To publish the same release with a suffix for the version:
```bash
ant publish-cvc5 -Dcvc5.releaseTag=cvc5-1.5.0 -Dcvc5.versionSuffix=-dev0
```

To publish a daily build of CVC5, execute the following command in the JavaSMT directory:
```bash
ant publish-cvc5 -Dcvc5.dailyReleaseTag=2025-03-31-34518c3
```

During the build process, our script automatically fetches binaries for Windows, Linux, and
macOS on x64 and arm64 and stores them under the file names expected by JavaSMT.


### Publishing OpenSMT

We prefer to use our own OpenSMT binaries and SWIG-based Java bindings.
We prefer to build directly on Ubuntu 22.04, where CMake, SWIG, and GCC are sufficiently up-to-date.
For simple usage, we provide a Docker definition/environment under `/docker`,
in which the following command can be run.

When using the Docker container, dependencies for GMP and JDK are already included for several platforms
and include the following directories:
- `/dependencies/gmp-6.2.1/install` for `x64-linux` and `arm64-linux`, and
- `/dependencies/jdk17-linux-aarch64`.

If you want to build your own dependencies, please apply the following steps:
Provide GMP from http://gmplib.org/ in version 6.3.0 (version 6.2.1 also works) and build GMP:
- For linux-x64 in directory $GMP_DIR_LINUX_X64:
  ```bash
  ./configure --enable-cxx --with-pic --disable-shared --enable-static --enable-fat
  make -j4
  ```
- For linux-arm64 in directory $GMP_DIR_LINUX_ARM64:
  ```bash
  ./configure --enable-cxx --with-pic --disable-shared --enable-static --enable-fat \
  --host=aarch64-linux-gnu \
  CC=aarch64-linux-gnu-gcc CXX=aarch64-linux-gnu-g++ LD=aarch64-linux-gnu-ld
  make -j4
  ```
For linux-arm64, provide JNI headers in a reasonable LTS version.
Download the zip archive from https://jdk.java.net/ and unpack it into $JDK_DIR_LINUX_ARM64
(e.g., https://download.java.net/java/GA/jdk17.0.2/dfd4a8d0985749f896bed50d7138ee7f/8/GPL/openjdk-17.0.2_linux-aarch64_bin.tar.gz).

To publish OpenSMT, checkout the [OpenSMT repository](https://github.com/usi-verification-and-security/opensmt).
Then execute the following command in the JavaSMT directory:
```bash
ant publish-opensmt \
    -Dopensmt.path=$OPENSMT_DIR \
    -Dopensmt.customRev=$VERSION \
    -Dgmp-linux-x64.path=$GMP_DIR_LINUX_X64 \
    -Dgmp-linux-arm64.path=$GMP_DIR_LINUX_ARM64 \
    -Djdk-linux-arm64.path=$JDK_DIR_LINUX_ARM64
```
Example:
```bash
ant publish-opensmt \
    -Dopensmt.path=/workspace/solvers/opensmt/opensmt \
    -Dopensmt.customRev=2.9.2 \
    -Dgmp-linux-x64.path=/dependencies/gmp-6.3.0/install/x64-linux \
    -Dgmp-linux-arm64.path=/dependencies/gmp-6.3.0/install/arm64-linux \
    -Djdk-linux-arm64.path=/dependencies/jdk17-linux-aarch64
```
The build scripts for OpenSMT ... :
- run for about 20 minutes (we build everything from scratch, two times).
- download Google-based test components (requires internet access).
- append the git revision of OpenSMT.
- produce two Linux (x64 and arm64) libraries, and publish them.

Finally, follow the instructions shown in the message at the end of the command.
The instructions for publication via SVN into the Ivy repository are not intended to be executed in the Docker environment,
but in the normal system environment, where some testing can be applied by the developer before the commit.


### Publishing Boolector

We prefer to use our own Boolector binaries and Java bindings.
Boolector's dependencies, mainly Minisat, requires GCC version 7 and does not yet compile with newer compilers.
We prefer to build directly on Ubuntu 18.04, where gcc-7 is the default compiler.
It should also be possible to set environment varables like CC=gcc-7 on newer systems.
For simple usage, we provide a Docker definition/environment under `/docker`,
in which the following command can be run.

To publish Boolector, checkout the [Boolector repository](https://github.com/Boolector/boolector).
Then execute the following command in the JavaSMT directory,
where `$BTOR_DIR` is the path to the Boolector directory and `$BTOR_VERSION` is the version number:
```bash
CC=gcc-7 ant publish-boolector -Dboolector.path=$BTOR_DIR -Dboolector.customRev=$BTOR_VERSION
```
Example:
```bash
ant publish-boolector -Dboolector.path=../boolector -Dboolector.customRev=3.2.4
```
Our build script will automatically append the git revision of Boolector, if available.

Finally, follow the instructions shown in the message at the end of the command.
The instructions for publication via SVN into the Ivy repository are not intended to be executed in the Docker environment,
but in the normal system environment, where some testing can be applied by the developer before the commit.


### Publishing Bitwuzla

We prefer to use our own Bitwuzla binaries and SWIG-based Java bindings.
We prefer to build directly on Ubuntu 24.04, where CMake, Meson, and the compilers are
sufficiently up-to-date. SWIG needs to be version 4.4.1, as the version of SWIG determines the
generated bindings; our Docker image builds it from source, because Ubuntu 24.04 only provides
SWIG 4.2.0. Since version 0.10.0, Bitwuzla requires C++20 library features that are
missing in the MinGW (GCC 10) of Ubuntu 22.04, so the Windows library cannot be built there.
As a consequence, the Linux libraries require at least `GLIBC_2.38` and `GLIBCXX_3.4.32`.
For simple usage, we provide a Docker definition/environment under `/docker`,
in which the following command can be run. While it's possible to build without the container, some
paths in the build script (`build/build-publish-solvers/solver-bitwuzla.xml`) are hardwired
and would have to be updated first

To publish Bitwuzla, checkout the [Bitwuzla repository](https://github.com/bitwuzla/bitwuzla). Then
execute the following command in the JavaSMT directory:
```bash
ant bitwuzla-generate-jni -Dbitwuzla.path=/workspace/bitwuzla
```

This will rebuild the JNI bindings for Bitwuzla with SWIG. To see the changes go to
`lib/source/native/libbitwuzla`, and then compare with git:

```bash
cd lib/source/libbitwuzla
git status
git diff
```

Also check if there are any new Java files in the `src` folder under 
`lib/source/native/libbitwuzla`. Normally, the changes for an update should be minimal, and
there should be no new files. If you find any `SWIGTYPE_p` classes, it means SWIG ran into a
class that it didn't understand, and simply created an opaque wrapper for the C++ object. Most
of the time, this is not what we want, and some updates to the SWIG script (`bitwuzla.i`) will
be necessary. 

While editing `bitwuzla.i`, you can rerun the command from above at any time to check your changes.
The command will also produce an updated patch containing the latest changes.
If there are more changes than just whitespace and timestamps, please commit the changes to JavaSMT.

Often, the problem is a new method that was added to the API with an argument or return type that 
is not handled correctly. The simple solution may then be to remove the new method by adding an
`%ignore` to the SWIG script. If the method is actually interesting to us, and we want to keep it,
it might be necessary to instantiate a `%template` or otherwise wrap the method to help SWIG handle
the types.

Often there will be no new files left once `bitwuzla.i` has been fixed. If there are still new
files left, they have to be added to git. Also remember to add the copyright header to all new
files, and make sure that new classes implement the `Reference` interface to allow tracking for
garbage collection. Normal classes can extend `AbstractReference` for convenience, see `Term.
java` for an example. If the class wraps a `std::vector` or similar, it will already extend a
different class. In that case the `Reference` interface can be implemented similar to how it's
done in `Vector_Int.java`.

Once the SWIG script has been fully fixed, we "commit" our changes, and build the actual binaries:
```bash
ant publish-bitwuzla \
    -Dbitwuzla.path=/workspace/bitwuzla \
    -Dbitwuzla.customRev=0.11.0
```

This command will first try to build the Java code for the bindings. If there is an error, it
aborts, and you can go back to the last step to fix the generated code. Otherwise, the script
continues to build binaries for all platforms, which can take several minutes. Dependencies like
GMP are handled automatically, and the script will add a git hash to the `customRev` version
string before finally publishing the binaries.

Finally, follow the instructions shown in the message at the end of the command.
The instructions for publication via SVN into the Ivy repository are not intended to be executed
in the Docker environment, but in the normal system environment, where some testing can be 
applied by the developer before the commit.


### Publishing (Opti)-MathSAT5

We publish MathSAT for Linux (x64 and arm64) and Windows (x64) systems at once.
The build process can fully be done on a Linux system, 
and requires several dependencies, such as gcc, x86_64-w64-mingw32-gcc, and aarch64-linux-gnu-gcc.
We prefer to use the Docker container based on Ubuntu 24.04
for compiling the dependencies and assembling the libraries.
Since MathSAT5 5.6.12, using Ubuntu 18.04 or 22.04 with older GLIBC no longer works!

First, [download the (reentrant!) Linux and Windows64 binary release](http://mathsat.fbk.eu/download.html) in the same version, unpack them.
Then provide the necessary dependencies (GMP/JDK for Linux (x64 and arm64) and GMP/JDK for Windows (x64))
as described in the compilation scripts (see `lib/native/source/libmathsat5j/compileFor<PLATFORM>.sh`).
The Ubuntu 24.04 container provides all of them automatically in the `/dependencies` folder, 
e.g. the `/dependencies/mathsat` folder provides GMP 6.3.0 configured for MathSAT5.
Then execute the following command in the JavaSMT directory,
where `$MATHSAT_PATH_<ARCH>` is the paths to the corresponding MathSAT root directory,
and `$MATHSAT_VERSION` is the version number of MathSAT (all-in-one command, runtime is about 10s):
```bash
ant publish-mathsat \
    -Dmathsat-linux-x64.path=$MATHSAT_PATH_LINUX_X64 \
    -Dgmp-linux-x64.path=$GMP_PATH_LINUX_X64 \
    -Dmathsat-windows-x64.path=$MATHSAT_PATH_WINDOWS_X64 \
    -Dgmp-windows-x64.path=$GMP_PATH_WINDOWS_X64 \
    -Djdk-windows-x64.path=$JDK_PATH_WINDOWS_X64 \
    -Dmathsat-linux-arm64.path=$MATHSAT_PATH_LINUX_ARM64 \
    -Dgmp-linux-arm64.path=$GMP_PATH_LINUX_ARM64 \
    -Djdk-linux-arm64.path=$JDK_PATH_LINUX_ARM64 \
    -Dmathsat.version=$MATHSAT_VERSION
```
Example (using the Ubuntu 24.04 container):
```bash
ant publish-mathsat \
     -Dmathsat-linux-x64.path=/workspace/solvers/mathsat/mathsat-5.6.12-linux-x86_64 \
     -Dgmp-linux-x64.path=/dependencies/mathsat/gmp-6.3.0-linux-x64 \
     -Dmathsat-windows-x64.path=/workspace/solvers/mathsat/mathsat-5.6.12-win64 \
     -Djdk-windows-x64.path=/dependencies/jdk17-windows-x64 \
     -Dgmp-windows-x64.path=/dependencies/mathsat/gmp-6.3.0-win-x64 \
     -Dmathsat-linux-arm64.path=/workspace/solvers/mathsat/mathsat-5.6.12-linux-aarch64 \
     -Dgmp-linux-arm64.path=/dependencies/mathsat/gmp-6.3.0-linux-arm64 \
     -Djdk-linux-arm64.path=/dependencies/jdk17-linux-aarch64 \
     -Dmathsat.version=5.6.19
```
Finally, follow the instructions shown in the message at the end.

A similar procedure applies to [OptiMathSAT](http://optimathsat.disi.unitn.it/) solver,
except that Windows is not yet supported and the publishing command is simpler:
```bash
ant publish-optimathsat -Dmathsat.path=$OPTIMATHSAT_PATH -Dgmp.path=$GMP_PATH -Dmathsat.version=$OPTIMATHSAT_VERSION
```
Example:
```bash
ant publish-optimathsat \
    -Dmathsat.path=/workspace/solvers/optimathsat/optimathsat-1.7.3-linux-64-bit \
    -Dgmp.path=/workspace/solvers/gmp/gmp-6.3.0-linux-x64 \
    -Dmathsat.version=1.7.3-sosy0
```


### Publishing Yices2

We expect one of the Ubuntu docker images to be used for building Yices2. While it's possible to
build the backend without the container, our build script relies on a preinstalled
dependency that is already included when using the docker image. Without it, some paths
would have to be changed, and the user would have to provide their own version of the dependency

#### 1. Build the Yices binaries and publish them locally

We provide a build script for Yices:
```shell
ant publish-yices2 \
    -Dyices2.version=2.8.0-prerelease \
    -Dyices2.revision=yices-2.8.0 \
    -Dyices2.java.revision=d906d0745db435647c483a603ae02415a476ecd9 \
    -Dyices2.cudd.revision=f54f533303640afd5dbe47a05ebeabb3066f2a25 \
    -Dyices2.libpoly.revision=c342ff1ad2f0cbcfc866b1ef024003ccc001add2
```

All flags are required, and the script checks them before it downloads or builds anything:

* `-Dyices2.version` is the version under which the binaries are published.
  Use the version of the Yices release, e.g., `2.8.0`, and optionally append a suffix that
  identifies our build, e.g., `2.8.0-prerelease`.
  It is only a name and does not select what is built.
  It is only required for `ant publish-yices2`.
* `-Dyices2.revision` selects the release of [Yices](https://github.com/SRI-CSL/yices2) that is
  built. Use the Git tag or the commit of the release, e.g., `yices-2.8.0`.
  We only build releases of Yices that are not licensed under GPL-3.0, i.e., Yices 2.8.0 or newer.
  The script fails if the file `LICENSE.txt` of the Yices sources is the text of GPL-3.0.
* `-Dyices2.java.revision` is the commit of the
  [Java bindings for Yices](https://github.com/SRI-CSL/yices2_java_bindings) that is built.
* `-Dyices2.cudd.revision` and `-Dyices2.libpoly.revision` are the commits of the dependencies
  [CUDD](https://github.com/ivmai/cudd) and [LibPoly](https://github.com/SRI-CSL/libpoly).
  We build Yices with the versions of its dependencies that Yices declares for its release.
  Yices 2.8.0 states them in two places:
  * in the file `etc/README.source` in the sources of Yices, in the instructions for installing
    LibPoly and CUDD ("The release uses LibPoly ... at ... and CUDD ... at ..."), and
  * in the file `RELEASE-INPUTS` that is attached to the
    [release of Yices on GitHub](https://github.com/SRI-CSL/yices2/releases),
    in the lines `libpoly-commit` and `cudd-commit`.

The script performs the following steps:

1. It clones CUDD, LibPoly, Yices, and the Java bindings into the directory `downloads`,
   and checks out the given revisions.
   If one of the directories `downloads/cudd`, `downloads/libpoly`, `downloads/yices2`, or
   `downloads/yices2_java_bindings` already exists, it is not downloaded again.
   In both cases the script fails if the directory is not at the commit that the flag requests.
   The error message names the directory; delete it (or run `ant clean`) and start again.
2. It downloads a JDK for Windows into `/dependencies`, because its header files are required
   for building the JNI library for Windows.
3. It applies our patches from `lib/native/source/yices2` and builds everything for Linux x64 and
   Windows x64. GMP is taken from `/dependencies` in the docker image.
   Yices, CUDD, LibPoly, and GMP are linked statically into the JNI libraries.
   The license texts and notices of all of them and of the Java bindings are added to `yices.jar`
   in the directory `META-INF/licenses`.
   A build step is skipped if its result already exists.
4. It copies the JNI libraries (`libyices2java.so` and `yices2java.dll`) and the JAR files of the
   Java bindings (binary, sources, and Javadoc) into the directory `dist/yices` and publishes them
   with the given version into the checkout of our Ivy repository in the directory `repository`.
5. It prints the `svn` commands for making the new version publicly available.
   The proposed commit message contains the four revisions.

The four revisions that were built are not stored in the published files.
Please also state them in the commit message of the commit in JavaSMT that changes the version of
`javasmt-solver-yices2` in `lib/ivy.xml`.

We provide additional `ant` targets for a more fine-grained build.
All of them except for the `clean` targets require the four flags for the revisions:

* `ant build-yices2-java` will build all binaries, but not publish them.
* `ant download-yices2-sources` will only download and check the sources of all four components.
  `ant download-cudd`, `ant download-libpoly`, `ant download-yices2`, and
  `ant download-yices2-java` do this for one component.
* `ant clean-yices2-java` will undo the last build step and delete the JNI bindings
* `ant clean-yices2` will undo the last two build step and delete the Yices binaries and the JNI
  bindings
* `ant clean` will also delete the directories `downloads/yices2`,
  `downloads/yices2_java_bindings`, `downloads/cudd`, and `downloads/libpoly`,
  i.e., the downloaded sources and everything that was built in them.
  The JDK in `/dependencies` is kept.
  Use it before building another release.

#### 2. Update JavaSMT

In `lib/ivy.xml` update the version of the dependency on `javasmt-solver-yices2`:

```xml
<dependency org="org.sosy_lab" name="javasmt-solver-yices2" rev="2.8.0-prerelease" conf="runtime-yices2->solver-yices2; contrib->sources,javadoc"/>
```

#### 3. Publish the binaries

Test the new version, then publish it to svn with the commands that `ant publish-yices2` printed:
```shell
svn add repository/org.sosy_lab/javasmt-solver-yices2/*-2.8.0-prerelease* repository/org.sosy_lab/javasmt-solver-yices2/*/*-2.8.0-prerelease*
svn ci repository/org.sosy_lab/javasmt-solver-yices2 -m"publish version 2.8.0-prerelease of Yices Solver (...)"
```

[Ivy Repository]: http://www.sosy-lab.org/ivy/org.sosy_lab/
