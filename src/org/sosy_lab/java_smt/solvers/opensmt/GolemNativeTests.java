/*
 * This file is part of JavaSMT,
 * an API wrapper for a collection of SMT solvers:
 * https://github.com/sosy-lab/java-smt
 *
 * SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>
 *
 * SPDX-License-Identifier: Apache-2.0
 */

package org.sosy_lab.java_smt.solvers.opensmt;

import org.junit.BeforeClass;
import org.junit.ClassRule;
import org.junit.rules.TemporaryFolder;
import org.sosy_lab.java_smt.solvers.golem.api.*;

import org.junit.Test;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;

import static com.google.common.truth.Truth.assertThat;
import static org.junit.Assert.assertEquals;


/*
Run 'build.sh' from lib/native/source/golem and then 'ant build', in order to generate and build the necessary JNI bindings for Golems "API"
Without the JNIs these tests are invalid. Run the tests using 'ant golem-test'.
 */
public class GolemNativeTests {

    @ClassRule
    public static final TemporaryFolder TMP = new TemporaryFolder();

    /*
    private static final String EXAMPLE = """
      (set-logic HORN)
      (set-option :produce-models true)

      (declare-fun I (Int Int) Bool)

      (assert
        (forall ((a Int) (b Int) (x Int))
          (=> (and (< a x) (< x b))
              (I a b))))

      (assert
        (forall ((a Int) (b Int))
          (=> (and (I a b) (< b a))
              false)))

      (check-sat)
      (get-model)
      """;
    */

    @BeforeClass
    public static void loadNativeLibrary() {
        System.out.println("java.library.path = " + System.getProperty("java.library.path"));

        try {
            System.loadLibrary("golemjni");
        } catch (UnsatisfiedLinkError e) {
            throw new IllegalStateException("Native library 'golemjni' not found. java.library.path: "
                                            + System.getProperty("java.library.path"), e);
        }
    }

    /*
    @Test
    public void returnsZero() throws IOException {
        Path instance = TMP.newFile("itp.smt2").toPath();
        Files.writeString(instance, EXAMPLE);
        int result = GolemNative.main(2, new String[] {"golem", instance.toString()});
        assertEquals(0, result);
    }
    */

    @Test
    public void golemTermLayer_buildsTerms() {
        ArithLogic logic = LogicFactory.getLAInstance(Logic_t.QF_LIA);

        PTRef a = logic.mkIntVar("a");
        PTRef zero = logic.mkIntConst("0");
        PTRef f = logic.mkLt(a, zero);

        assertThat(f).isNotEqualTo(zero);
        assertThat(logic.pp(f)).contains("a");
        assertThat(logic.pp(a)).isEqualTo("a");
    }

    @Test
    public void golemChcSystem_acceptsClause() {
        ArithLogic logic = LogicFactory.getLAInstance(Logic_t.QF_LIA);
        ChcSystem system = new ChcSystem();

        PTRef x = logic.mkIntVar("x");
        PTRef p = logic.mkBoolVar("P");

        UninterpretedPredicate headPred = new UninterpretedPredicate();
        headPred.setPredicate(p);
        ChcHead head = new ChcHead();
        head.setPredicate(headPred);

        InterpretedFla fla = new InterpretedFla();
        fla.setFla(logic.mkGeq(x, logic.mkIntConst("0")));
        ChcBody body = new ChcBody();
        body.setInterpretedPart(fla);
        body.setUninterpretedPart(new VectorUninterpretedPredicate());

        system.addClause(head, body);
        assertThat(system.getClauses().size()).isEqualTo(1);
    }

    // TODO: add (more) tests
}