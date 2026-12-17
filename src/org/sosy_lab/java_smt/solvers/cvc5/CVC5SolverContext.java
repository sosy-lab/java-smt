// This file is part of JavaSMT,
// an API wrapper for a collection of SMT solvers:
// https://github.com/sosy-lab/java-smt
//
// SPDX-FileCopyrightText: 2024 Dirk Beyer <https://www.sosy-lab.org>
//
// SPDX-License-Identifier: Apache-2.0

package org.sosy_lab.java_smt.solvers.cvc5;

import com.google.common.annotations.VisibleForTesting;
import com.google.common.base.Preconditions;
import com.google.common.base.Splitter;
import com.google.common.base.Splitter.MapSplitter;
import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import io.github.cvc5.CVC5ApiRecoverableException;
import io.github.cvc5.Solver;
import io.github.cvc5.TermManager;
import java.util.Map.Entry;
import java.util.Set;
import java.util.function.Consumer;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.common.configuration.Configuration;
import org.sosy_lab.common.configuration.InvalidConfigurationException;
import org.sosy_lab.common.configuration.Option;
import org.sosy_lab.common.configuration.Options;
import org.sosy_lab.common.log.LogManager;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.FloatingPointRoundingMode;
import org.sosy_lab.java_smt.api.InterpolatingProverEnvironment;
import org.sosy_lab.java_smt.api.OptimizationProverEnvironment;
import org.sosy_lab.java_smt.api.ProverEnvironment;
import org.sosy_lab.java_smt.api.SolverContext;
import org.sosy_lab.java_smt.basicimpl.AbstractNumeralFormulaManager.NonLinearArithmetic;
import org.sosy_lab.java_smt.basicimpl.AbstractSolverContext;

public final class CVC5SolverContext extends AbstractSolverContext {

  @Options(prefix = "solver.cvc5")
  private static final class CVC5Settings {

    @Option(
        secure = true,
        description = "apply additional validation checks for interpolation results")
    private boolean validateInterpolants = false;

    @Option(
        secure = true,
        description =
            "Further options that will be passed to CVC5 in addition to the default options. "
                + "Format is 'key1=value1,key2=value2'")
    private String furtherOptions = "";

    private final ImmutableMap<String, String> furtherOptionsMap;

    private CVC5Settings(Configuration config) throws InvalidConfigurationException {
      config.inject(this);

      MapSplitter optionSplitter =
          Splitter.on(',')
              .trimResults()
              .omitEmptyStrings()
              .withKeyValueSeparator(Splitter.on('=').limit(2).trimResults());

      try {
        furtherOptionsMap = ImmutableMap.copyOf(optionSplitter.split(furtherOptions));
      } catch (IllegalArgumentException e) {
        throw new InvalidConfigurationException(
            "Invalid CVC5 option in \"" + furtherOptions + "\": " + e.getMessage(), e);
      }
    }
  }

  // creator is final, except after closing, then null.
  private CVC5FormulaCreator creator;
  private final TermManager termManager;
  private final Solver solver;
  private final ShutdownNotifier shutdownNotifier;
  private final int randomSeed;
  private final CVC5Settings settings;
  private boolean closed = false;

  private CVC5SolverContext(
      CVC5FormulaCreator pCreator,
      CVC5FormulaManager pManager,
      ShutdownNotifier pShutdownNotifier,
      TermManager pTermManager,
      Solver pSolver,
      int pRandomSeed,
      CVC5Settings pSettings) {
    super(pManager);
    creator = pCreator;
    shutdownNotifier = pShutdownNotifier;
    randomSeed = pRandomSeed;
    termManager = pTermManager;
    solver = pSolver;
    settings = pSettings;
  }

  @VisibleForTesting
  static void loadLibrary(Consumer<String> pLoader) {
    loadLibrariesWithFallback(pLoader, ImmutableList.of("cvc5jni"), ImmutableList.of("libcvc5jni"));

    // disable CVC5's own loading mechanism,
    // see io.github.cvc5.Util#loadLibraries and https://github.com/cvc5/cvc5/pull/9047
    System.setProperty("cvc5.skipLibraryLoad", "true");
  }

  @SuppressWarnings({"unused", "resource"})
  public static SolverContext create(
      LogManager pLogger,
      Configuration pConfig,
      ShutdownNotifier pShutdownNotifier,
      int randomSeed,
      NonLinearArithmetic pNonLinearArithmetic,
      FloatingPointRoundingMode pFloatingPointRoundingMode,
      Consumer<String> pLoader)
      throws InvalidConfigurationException {

    CVC5Settings settings = new CVC5Settings(pConfig);

    loadLibrary(pLoader);

    // The TermManager is the central class for creating expressions/terms/formulae.
    // We keep this instance available until the whole context is closed.
    TermManager termManager = new TermManager();

    // Create a new solver instance
    // We'll use this instance in some of the formula managers for simplifying terms and declaring
    // datatypes. The actual solving is done on a different instance that is created by
    // newProverEnvironment()
    Solver newSolver = new Solver(termManager);

    try {
      setSolverOptions(newSolver, randomSeed, settings.furtherOptionsMap);
    } catch (CVC5ApiRecoverableException e) { // we do not want to recover after invalid options.
      throw new InvalidConfigurationException(e.getMessage(), e);
    }

    CVC5FormulaCreator pCreator = new CVC5FormulaCreator(termManager, newSolver);

    // Create managers
    CVC5UFManager functionTheory = new CVC5UFManager(pCreator);
    CVC5BooleanFormulaManager booleanTheory = new CVC5BooleanFormulaManager(pCreator);
    CVC5IntegerFormulaManager integerTheory =
        new CVC5IntegerFormulaManager(pCreator, pNonLinearArithmetic);
    CVC5RationalFormulaManager rationalTheory =
        new CVC5RationalFormulaManager(pCreator, pNonLinearArithmetic);
    CVC5BitvectorFormulaManager bitvectorTheory =
        new CVC5BitvectorFormulaManager(pCreator, booleanTheory);
    CVC5FloatingPointFormulaManager fpTheory =
        new CVC5FloatingPointFormulaManager(pCreator, pFloatingPointRoundingMode);
    CVC5QuantifiedFormulaManager qfTheory = new CVC5QuantifiedFormulaManager(pCreator, newSolver);
    CVC5ArrayFormulaManager arrayTheory = new CVC5ArrayFormulaManager(pCreator);
    CVC5SLFormulaManager slTheory = new CVC5SLFormulaManager(pCreator);
    CVC5StringFormulaManager strTheory = new CVC5StringFormulaManager(pCreator);
    CVC5EnumerationFormulaManager enumTheory = new CVC5EnumerationFormulaManager(pCreator);
    CVC5FormulaManager manager =
        new CVC5FormulaManager(
            pCreator,
            functionTheory,
            booleanTheory,
            integerTheory,
            rationalTheory,
            bitvectorTheory,
            fpTheory,
            qfTheory,
            arrayTheory,
            slTheory,
            strTheory,
            enumTheory);

    return new CVC5SolverContext(
        pCreator, manager, pShutdownNotifier, termManager, newSolver, randomSeed, settings);
  }

  /**
   * Set common options for a CVC5 solver.
   *
   * @throws CVC5ApiRecoverableException from native code.
   */
  static void setSolverOptions(
      Solver pSolver, int randomSeed, ImmutableMap<String, String> furtherOptions)
      throws CVC5ApiRecoverableException {
    pSolver.setOption("seed", String.valueOf(randomSeed));
    pSolver.setOption("output-language", "smtlib2");

    // Enable support for arbitrary size floating-point formats
    pSolver.setOption("fp-exp", "true");

    for (Entry<String, String> option : furtherOptions.entrySet()) {
      pSolver.setOption(option.getKey(), option.getValue());
    }
  }

  @Override
  public String getVersion() {
    return "CVC5 " + solver.getVersion();
  }

  @Override
  public void close() {
    if (!closed) {
      solver.close();
      // CVC5 frees the native memory of its objects automatically via the garbage collection of
      // Java, once the Java objects are no longer reachable. Thus, closing an object or calling
      // deletePointer() is not strictly needed, but it frees the native memory immediately.
      // Closing the TermManager frees its native memory and all objects that were created with it,
      // e.g., terms, sorts, and the solvers of provers that are still open.
      // Using such an object afterwards throws an IllegalStateException.
      // CVC5 requires that the TermManager is closed from the thread that is using it,
      // closing it more than once has no further effect.
      termManager.close();
    }
    creator = null;
    closed = true;
  }

  @Override
  public Solvers getSolverName() {
    return Solvers.CVC5;
  }

  @Override
  public ProverEnvironment newProverEnvironment0(Set<ProverOptions> pOptions) {
    Preconditions.checkState(!closed, "solver context is already closed");
    return new CVC5TheoremProver(
        creator,
        shutdownNotifier,
        randomSeed,
        ImmutableSet.copyOf(pOptions),
        getFormulaManager(),
        settings.furtherOptionsMap);
  }

  @Override
  protected boolean supportsAssumptionSolving() {
    return false;
  }

  @Override
  protected InterpolatingProverEnvironment<?> newProverEnvironmentWithInterpolation0(
      Set<ProverOptions> pOptions) {
    Preconditions.checkState(!closed, "solver context is already closed");
    return new CVC5InterpolatingProver(
        creator,
        shutdownNotifier,
        randomSeed,
        ImmutableSet.copyOf(pOptions),
        getFormulaManager(),
        settings.furtherOptionsMap,
        settings.validateInterpolants);
  }

  @Override
  protected OptimizationProverEnvironment newOptimizationProverEnvironment0(
      Set<ProverOptions> pSet) {
    throw new UnsupportedOperationException("CVC5 does not support optimization");
  }
}
