# Statement review tests

The author-approved R0 sequence separates pre-review checks from later proof-bearing Lean examples. No proof occurs in the R2 library. [Cases.tsv](Cases.tsv) records an intended positive exercise and a premise or limit to inspect for **each** closed draft statement. It is a test plan. An entry does not certify satisfiability or claim a counterexample to every possible weaker formulation. For the 20 matrix cases use every constituent listed in [Matrix.tsv](../../Evidence/Matrix.tsv).

* Run `lake exe audit` after building the declarations. It checks the source inventory, the compiled definition types, and reduction of the 20 actual dispatch expressions to their recorded conjunctions.
* Run `python3 Audit/Sanity/finite.py` for small, independently enumerated distributions. These arithmetic checks have no dependency on Lean declarations and are not intended to establish correspondence to them.
* After independent line review, author approval and the R3 source freeze, write the Lean inhabitation and dropped-premise tests outside the statement import closure. Test admissible classes with real members. Reject vacuous admissions and hypotheses restating the claimed conclusion. Record unsupported cases explicitly.
* For VII.C and the four concrete rows, [ProfileGaps.tsv](../../Evidence/ProfileGaps.tsv) gives the reason a positive experiment cannot yet be built from the authorized material. No concrete theorem or dropped-premise test is claimed there.
