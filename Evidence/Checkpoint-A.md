# Checkpoint A · 23 December 2026

**Ready for an independent statement review.** This local R2 candidate targets paper `7b11d99243130e4bed22da44c339080318241b19`. The previous local statement draft `1e588c063262e0077eec84e4c3faf6a384110284` remains pinned. No statement has been frozen here. The paper, submission and earlier proof editions are unchanged.

## Scope

| Inventory | Result |
|---|---|
| [Paper](Sources.tsv) and [labels](Labels.tsv) | 24 source files. 97 distinct labels on 96 lines, including both IV.B labels on line 48. 94 labels are active, 78 in scope. All 78 resolve in Lean. |
| [Changes](LabelDelta.tsv) | Of 100 previous anchors, 54 spans changed and 43 stayed identical. Only `sec:lean-lessons`, `tab:audit` and `tab:scope-legend` disappeared. The scope field here records the earlier classification. |
| [Drafts](Statements.tsv) | 87 closed Prop definitions, covering all 17 named results and 70 supporting statements. 26 are flagged for joint review with the [candidate appendix](PaperProposals/concrete-algorithms.tex). |
| [Reuse](Matrix.tsv) | 20 reductions of `Paper.Reuse.cell`, indexed by five operations and four properties. |
| [Source tracking](Provenance.tsv) | 203 rows for the new application and service definitions. 139 interpretations by reference to 51 earlier source files, 16 by citation, 48 paper-derived. A referenced source is a basis for a definition. Source identity and equivalence of the two realizations are separate questions. |
| [Gaps](PaperGaps.tsv) | All 23 application rows are in the [decision list](GapDecisions.tsv). One resolved, two by citation, four interpreted, ten by reference, four narrowed and two deferred. Three general decisions are recorded separately. |

IV exposes the budgeted resource class, limits the issuance result to a public verifier with a vector log and makes the local-input and setup dependencies explicit. [Independent setup](../CredProofs/Paper/Generic/Independent.lean) adds `Lem.completeProjection`, `Lem.tapeProjection` and `Lem.visibleProjection`. These are reviewable statements.

## Critical review points

* Review [VII.C](../CredProofs/Paper/Concrete/Attribution.lean) together with the [installation requirements](../CredProofs/Schemes/Installation.lean). The provider must equal the delayed program, including the report and counts. This premise gives no estimate on the distance from the eager service. Recovery, exposure, call budgets and expected execution bounds are conclusions. The delayed program must still be realized by unfolding for each of the four rows (U19–U22).
* The negative example at [Attribution.lean](../Audit/Sanity/Attribution.lean#L238) drops random partner order alone. The empty search gives miss probability one against a bound of three quarters. The positive example has a real signing call and checks the reporter equality by reflexivity. Neither example proves a general result.
* S14 keeps every attempt in the private nonce trail. S16 uses independent nonzero issuer coordinates. The issuer-law fee applies only for a comparison with the full-field convention. S17 gives the auxiliary signature only to the reporting client. Its maximum-atom comparison is against the independent earlier candidate. S21 denies an over-cap disclosure atomically, releases the key on an empty roster, and caches a successful release.
* The BBS private supplier has a finite example at order three and a parameterized [sampler statement](../CredProofs/Paper/Concrete/Issuers.lean#L58). U18 still requires proving the statement and applying it to the registered scalar order. The [numerical crosswalk](PaperProposals/Checks.tsv) separates checked arithmetic from the wallet assumptions it needs.
* S08, S12, S13 and S22 have reduced scope. S06 and S23 are deferred as security results. See the [obligations](Obligations.tsv) for controller, replay, native reader, tape and comparison requirements. The proposed appendix records an interpretation for review, without changing the manuscript.

## Validation

[Receipts](Checks.tsv) identify the final runs by digest. The audit covered 72 statement modules, 13 pinned packages, 2,080 stored declarations and 13,920 first-party references. It found no additional axioms beyond the permitted set of `propext`, `Classical.choice` and `Quot.sound`. Three disjoint isolated replay partitions cover exactly the 72 modules. Fresh replay from the aggregate `CredProofs` root passed in 159 seconds. The source check matched 99 local Lean, test and build inputs with their tested copies. A final cross-check covering those files plus the audit and index inputs matched all 123 files.

The [sanity suite](../Audit/Sanity/Cases.tsv) checked 87 positive specializations and 16 negative probes. The latter cover 15 named results and the pseudonym equation. The two constructive separations have positive examples. The suite inspected 245 stored declarations across 21 test modules and ran 25 independent finite checks. No general paper theorem is claimed by this validation.

Earlier development checks caught two misplaced test references and a generated unsafe constructor-index helper. The final source uses ordinary sums and finite indices for the four affected alternatives. No trust check was relaxed. An earlier ill-typed test run triggered compiler panics, including one in explicit boxing. Corrected tests and all final checks passed. The compiler cause remains unconfirmed. This result is independent of the earlier multi-module checker crash and implies no upstream fix.

**Next decision** — Approval to start R3 with a different reviewer. Limit the inputs to the pinned paper, candidate appendix, statement closure and source-to-declaration map. Report any findings before editing. A freeze and proofs require later approval.
