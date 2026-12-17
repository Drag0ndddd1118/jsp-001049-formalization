/-
Copyright (c) 2026 Qin Zhao (Drag0ndddd1118). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Root submission entrypoint for JSP-001049 (MathDB — Algorithmic Mordell Conjecture).
Re-exports the target declarations from `JSP1049` and verifies their axiom dependencies.
-/
import JSP1049

export JSP1049 (alg partrec_alg algorithmic_mordell algorithmic_mordell_coverage)

#check @JSP1049.partrec_alg
#check @JSP1049.algorithmic_mordell
#check @JSP1049.algorithmic_mordell_coverage

#print axioms JSP1049.partrec_alg
#print axioms JSP1049.algorithmic_mordell
#print axioms JSP1049.algorithmic_mordell_coverage
