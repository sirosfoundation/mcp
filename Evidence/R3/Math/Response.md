# Statement review after the mathematical check

The input was the local statement candidate at `a03282d4c11140aa6e6426e14c1f96ee726b3ab2` for manuscript `7b11d99243130e4bed22da44c339080318241b19`. The paper text and cited proof edition have not changed. The statements remain subject to review. Paths below are relative to [CredProofs](../../../CredProofs).

| Item | Disposition | Check |
|---|---|---|
| M1 | Fixed | `Primitives/Authentication.lean` 10–19 owns generation and signing, including signer state. `Model/Early.lean` 12–19, 36–41, 49–52 and 109–114 use a public policy on issuer and vector, then the same scheme transition on the requested vector in both games. A signing refusal may advance state. Only a returned credential appends a row. Repeats append again. The scheme provider is still responsible for its algorithms and security. |
| M2 | Fixed by interpretation | `Model/Projection.lean` 24–32 and `Model/Members.lean` 35–41 use the honest pair (u, sᵢ). Only the other member parameters remain on the projection tape beside the original tape. The check compares the submitted u to the challenge. [M2](../../PaperGaps.tsv) records the conflict with Appendix A lines 32–34 and the decision to use the IV.B convention. |
| M4 | Independence already present. Joint specialization added | `Model/Independent.lean` 20–54 draws independent setups and responses for each fixed input. `Paper/Generic/Members.lean` 92 and `Paper/Generic/AppendixA.lean` 85 keep the refusal-aware implications. `Lem.memberPerfect` at `Members.lean` 107 adds both zero local failure hypotheses and concludes zero failure together with the privacy sum. |
| M5 | Fixed | `Paper/Generic/Edits.lean` 23–29 fixes a single simulator on the smaller public input. The same deletion acts on the two extending laws. The coverage premise must still be instantiated with eligible old inputs. |
| M6 | Already bounded | `Paper/Generic/Edits.lean` 33–39 imposes F ≤ 1 and δ ≤ 1. `Paper/Generic/Transfer.lean` 82–92 imposes δ ≤ 1 and clips F + μ to 1. The slope of the displayed affine bound is 1 − δ. An arbitrary larger δ would not justify monotonicity on [0,1]. |
| M7 | Already included in the comparison. Discharge clarified | `Schemes/Accounting.lean` 121–136 and `Schemes/Multiple.lean` 101–110 retain the real keyed decision on either path. `Schemes/Roster.lean` 33–42 charges four reads even for a rejected funded call. A resubmission is part of the same continuation on the jointly compared packet and table. See below. |
| M8 | Already quantified | `Model/Interleaved.lean` 43–48 fixes the enrollment secret h and a supported signature. `Schemes/Installation.lean` 38–60 checks enrollment including the holder scalar and quantifies the comparison over h and sig. Neither is supplied to the public notice algorithm. |
| M9 | Added | `Paper/Generic/SharedOracle.lean` 69 states the two prefix laws and real-path mean for one fixed pair before averaging at `Th.history` line 39. The public simulator is fixed before g and w. |

## Keyed resubmissions

Fix the issuer key and the prior controller state. A funded verification of a released packet, or of any other submitted packet, uses the same four table operations and the same decision rule after either display. Postprocessing the joint display and table laws therefore cannot increase their distance. The four reads per verification still increase the prior table cover. The abstract comparison allows whatever discrepancy is covered by its stated distance. It cannot certify exact acceptance of every simulated release solely from a nonzero distance bound. [U22](../../Obligations.tsv) specifically requires a direct keyed final-test check on released simulated packets for the stronger application statement in VII.D. The argument does not cover a different verification interface, hidden changes to the table, or post-challenge verification access.

## Checks

All [141 source and audit inputs](ValidationInputs.sha256) agreed with the validation copy. Their manifest SHA-256 is `bedce11c7e15d86ba52b16fa39f8674bd1f3b72c880bd74d7b18ce339061442f`. The existing layer, closure, label, provenance and trust checks are retained. The register now expects two additional supporting propositions and one additional interpreted gap. The [sanity examples](../../../Audit/Sanity/Cases.tsv) exercise all 107 statements. These are examples and statement checks. They do not prove the general implications.

The [declaration delta](DeclarationDelta.tsv) compares direct source blocks against the parent. It counts twelve edited definitions and two additions. It does not purport to count transitive effects. [Check receipts](../../Checks.tsv) record the successful runs. The [development receipt](DevelopmentRuns.tsv) retains the first test failure on a positional constructor in Extra.lean. That fixture was updated for the three new scheme fields before the full suite passed.

| Job | Result |
|---|---|
| R370 | Build passed with the pinned dependencies. |
| R371 | All 82 individual module replays and the fresh whole-library replay passed in 370 seconds. |
| R373 | All 26 test modules, 390 stored test declarations and 25 finite checks passed. |
| R374 | 2,631 compiled declarations, 18,629 first-party references, 17 named and 90 supporting propositions, 21 interfaces, 20 matrix reductions, 247 reachable scheme inputs and 288 provenance rows passed. |
