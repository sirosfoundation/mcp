# Release review for paper 20a2cb0

The 107 registered propositions and 17 headline aliases check against [CR-7](Freeze.md). The additional results live in the proof layers. No statement, manuscript file or citation changed. This checkpoint is local. The submission still refers to the earlier artifact.

## Paper links

[ProofLinks.tsv](ProofLinks.tsv) covers the four requested macros in active sources at `20a2cb00a1f53414e1f76ae8663ceab6cef3c1fd`. The paper source hashes are in [Sources.tsv](Sources.tsv). The four counts are 166 core, 164 application, 24 attribution and 14 verification occurrences. The inactive files are `annexes/contract-review.tex` and `annexes/presentation-insights.tex`. Neither contributes any entries.

| Category | All active occurrences | Previously flagged | Meaning |
|---|---:|---:|---|
| A | 349 | 13 | The existing development supplies the result, interface, or indicated combination of lemmas. |
| B | 7 | 7 | The paper makes a mathematical claim. This pass supplies the missing proof outside the frozen statements. |
| C | 12 | 12 | The text describes a previous artifact. The listed target is the nearest comparison only. |
| Total | 368 | 32 | Occurrences can repeat a declaration. |

[LinkReview.tsv](LinkReview.tsv) contains the 32 flagged occurrences. Each has one category. The `original` column preserves the locator printed in the paper. At `applications.tex:221`, the application macro for `KeyedSplit.lean:42` points into a directory that lacks the file. The reference declaration is in `Attribution/KeyedSplit.lean:42`, also the target of an attribution macro. This accounts for 241 distinct printed locators and 240 resolved reference locators.

For each row, read the space-separated current names and locations in matching order. The `check` column gives the reason for the comparison. A definition can supply a typed interface. A joint route uses the listed results together. A specialized route has the stated installation restrictions. [ArtifactNotes.tsv](ArtifactNotes.tsv) gives the C rows and the additional historical comparisons in the text, including the audit macros. They have no effect on the four-macro counts.

R1110 confirmed that all 259 distinct current names occur in the compiled concrete root and have the indicated owning modules. Source inspection located all 611 name occurrences on the indicated lines. The mathematical correspondence is a reading of the statements. These checks do not prove equivalence of the two libraries, their games or their program classes.

## What was added

| Paper | Current result | Scope |
|---|---|---|
| Applications 200, recovery 295 | [Diary.only_on_corruption](../CredProofs/Theory/Oracle/Origins.lean) | In a reachable real service state, an explicit holder-secret and credential reply requires corruption. A cached reply still requires a corruption call. This is a property of the typed reply. |
| Cores 19 | [Disclosure.raw_injective and raw_allowance](../CredProofs/Theory/Composition/Disclosure.lean) | Uniqueness at a holder follows from injectivity on admitted vectors. Otherwise add the probability of distinct admissible preimages for that same row and encoding. |
| Recovery 214–216 | [Diary.provenance](../CredProofs/Theory/Oracle/Origins.lean) | The actual service log is chronological. Each direct entitlement or promoted row has a supported signature. A promotion identifies an earlier reservation with that exact slot, request, holder secret and credential. Promotions are unique by slot. |
| Evidence 182–188 | [Growing.fromSiblings](../CredProofs/Theory/Growing/Final.lean) | One family of samplers and one component knowledge and binding policy serve both the presentation and early issuance reductions. |

The trace proof uses [the original transitions](../CredProofs/Model/Service.lean) and [the actual adaptive execution](../CredProofs/Model/Interleaved.lean). A supporting private history exists for each supported outcome. The proof does not expose a history to the strategy. Requests include the whole holder point and vector when required by the keyed application. The grouped, multiple-credential release uses its own argument. Being entitled under a row does not establish a presenter's identity.

The archived all-parameter interfaces at `annexes/evidence.tex:173–174` are historical. The supplementary [supported_complete and supported_private](../CredProofs/Theory/Growing/Support.lean) restrict all-parameter bounds to supported inputs with the same errors and simulators. Neither implication is used backwards.

### Growing suites

At size n, let M be one plus the number of predicate occurrences. [Point.finite](../CredProofs/Theory/Growing/Point.lean) bounds opening recovery failure by M times the sum of mean component error and mean sibling sampling error, plus one binding advantage and one distance for the exposed state. [The mean](../CredProofs/Theory/Growing/Rates.lean) is the expectation at an independently sampled uniform index, including the core. It is defined even for zero predicates.

[The joint result](../CredProofs/Theory/Growing/Joint.lean) uses local bit provers and readers chosen over the entire family before sampling an index. The presentation and issuance projections have separate closure conditions. Each local reader used in the reduction must admit an implementation in law on the actual projected data. [Splitting one bit string](../CredProofs/Theory/Growing/Siblings.lean) samples the sibling parameters independently of the original prover bits or simulated wallet return. In early issuance the reader sees the public issuer descriptor, returned wallet state and nonce. The actual issuer interaction and log are retained. The forwarding client has the original signing cap in its type. Its genuine forgery advantage is additional.

The asymptotic conclusion assumes polynomial M, negligible mean component, sampling and simulation errors, negligible state discrepancy, eligible programs, binding and signing security, and the honest hypotheses including public hiding and perfect local completeness. It gives perfect reliability, chosen-statement knowledge, fixed-input statistical simulation, logged recovery and negligible unsupported acceptance. This is the independent-setup model with early issuance. There is no derivation of an efficient reader from its information alone, a total running time, or a shared random oracle theorem.

## Appendix experiments

| Row | Decision | Evidence and boundary |
|---|---|---|
| S06 | Resolved | [RangeExample](../CredProofs/Security/Concrete/RangeExample.lean) checks both five-attribute records and fresh honest presentations conditional on issuance. [RangeJoint.joint](../CredProofs/Applied/RangeJoint.lean) prices acceptance together with no eligible row on the original experiment. The example bases show functional compatibility. Binding and other residuals remain explicit. |
| S08 | Interpreted | [BudgetedSearch.prefix_law](../CredProofs/Security/Concrete/BudgetedSearch.lean) and [BudgetedDate.price](../CredProofs/Applied/BudgetedDate.lean) share one original and at most t reruns across three challenges. Four limited tests keep that original. The extra tail is (q₂+7)/(t+1) once. |
| S12 | Resolved | [DirectPs](../CredProofs/Applied/DirectPs.lean) fixes key, signing draw and nonce before averaging. A pre-draw cover gives m/r for either installed choice. |
| S13 | Resolved | [TwoWallets](../CredProofs/Applied/TwoWallets.lean) charges m/r plus 2⁻²⁵⁰ once for matching visible data. [PsClear.equal](../CredProofs/Applied/PsClear.lean) gives direct equality at zero cover. |
| S22 | Interpreted | [FullKeyed](../CredProofs/Applied/FullKeyed.lean) treats the registered two-commitment example. The comparison fixes both prior tables, public simulation uses the required freshness, and the valid held-credential acceptance rate is (1−1/r)⁴. |
| S23 | Resolved | [RangeExperiment](../CredProofs/Security/Concrete/RangeExperiment.lean) retains both signing attempts, even on first refusal, and one display if both succeed. The real choices agree and fresh simulation is exact. |

For S23 the marker-sensitive distance is the key average of (1−1/r)² · (1−(b_K+1)⁻³)ᵗ for a finite pre-draw cover of prior reply words. A signing stop precedes the nonce and keeps the refusal markers. A simulator timeout has no markers. The proof uses the public count and first-match tally. It makes no claim that every internal step agrees with an archived evaluator. The earlier capped-retry history and the four-entry device application remain with the companion artifact.

## Validation

* [The move](Move.md) has its own control and release commits. The source check matched 46 renames and all 191 changed lines, including two re-export indices. The strict object comparison R1078 failed on 136 generated bodies. The old and new names pair exactly, and all 490 types matched. No exception was added to the comparison.
* R1080 built the post-move tree from empty first-party output. R1081 replayed each of the 453 modules and the three fresh roots. R1104 verified [473 inputs](R5/Inputs1082.sha256).
* R1103 built the final root with empty first-party output and pinned dependency caches in 86 seconds. R1105 verified 8,969 declarations in 465 modules against the three permitted axioms. The statement-only index is the remaining module among the 466 files. [Dependencies.tsv](Dependencies.tsv) lists all 33 checked roots, 173 required occurrences and 41 exact or prefix exclusions from [Audit/Reuse.lean](../Audit/Reuse.lean).
* The final tree has 15 new or edited sources and 12 further modules importing them transitively. R1106, R1107 and R1111 replayed those 27 modules, including every affected application, and replayed the full VII and concrete roots from scratch. The [replay record](R5/ReplayCoverage.tsv) identifies the check for every module. The other 439 modules have the identical transitive inputs already checked at R1081. R1106 matched all [486 final inputs](R5/Inputs1103.sha256).
* [Checks.tsv](Checks.tsv) retains successes and failures with timestamps, limits and log digests. The [source checks](../Audit/layers.py) and [anonymity check](../Audit/anonymity.py) cover the final local tree. A new review archive and independent reproduction are outside this checkpoint.
