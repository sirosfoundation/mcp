# Evidence review for paper e7bf661

[CR-8](CR8.md) records the checked local refactor, the new [manifest](Statements-CR8.sha256) and the [dependency table](Dependencies.tsv). The four concrete attribution rows have the same statements and proofs. The generic result uses a decomposition premise with three unconditional discharge proofs. There are now 110 registered results, including the original 17 headline aliases. The earlier tags retain the original sources. The [current comparison](LabelDelta-e7bf661.tsv) links the paper to the endpoint of the [historical comparison](LabelDelta.tsv). Of 100 labels on 99 source lines, 93 retain the same span digest and six have revised text. The new label `tab:notation` is outside the formal scope. All 17 named mathematical environments and the labelled equations retain their exact source text. The earlier published checkpoint starts at `b4d139c6`. The paper source at the revision below still links to the older artifact.

## Paper links

[ProofLinks.tsv](ProofLinks.tsv) covers all seven proof link macros in active sources at `e7bf6611886bc1edf741c93a504858180bcf208f`. The paper source hashes are in [Sources.tsv](Sources.tsv). All 396 macro calls have identical arguments. The 22 occurrences in `annexes/proofs.tex` moved down 73 lines. The map counts 166 core, 164 application, 24 attribution, 14 verification, 2 direct source, 2 holder and 24 audit references. The inactive files are `annexes/contract-review.tex` and `annexes/presentation-insights.tex`.

| Category | All active occurrences | Flagged for review | Meaning |
|---|---:|---:|---|
| A | 348 | 15 | An existing declaration or combination supplies the indicated result or interface. |
| B | 12 | 12 | A mathematical claim needed an additional proof in the realization layer. |
| C | 36 | 36 | The paper describes an earlier artifact or audit. A nearby check may cover only part of that description. |
| Total | 396 | 63 | Repeated references count individually. |

[LinkReview.tsv](LinkReview.tsv) contains the flagged subset. L001–L368 retain the previous occurrence numbers. L369–L396 cover the remaining three macros. L168, L174 and L301 now identify general rate proofs and move to B. The two holder links also use new B proofs. The two transcript-tree references select the existing [success and expected-cost theorem](../CredProofs/Theory/Trees/Full.lean). The 24 audit references are C.

Read space-separated names and locations in matching order. For an audit link, `audit_line` identifies the nearest code in [Audit/Reuse.lean](../Audit/Reuse.lean). Eleven audit references have related checks. The remaining thirteen say `none` and have individual explanations in [ArtifactNotes.tsv](ArtifactNotes.tsv). That file covers every C occurrence plus 13 contextual notes. The original reporter exclusions, named controls and module counts remain specific to the earlier artifact.

At `applications.tex:221`, the printed application path for `KeyedSplit.lean:42` is missing. The file is in `Attribution/KeyedSplit.lean:42`. The intended macro is `\attrproof{KeyedSplit}{42}`. This accounts for 259 distinct printed locators and 258 resolved locators. The `original` column preserves the printed path.

R1127 confirmed that all 268 distinct current declaration names occur in the compiled concrete root and have the indicated owning modules. Source inspection located all 654 named references on the indicated lines. The mathematical correspondence is a reading of the statements. These checks do not prove equivalence of the two libraries, their games or their program classes.

## Acceptance and release

Write a = 1 − 1/r. A held credential has already passed issuance. The holder blinding and each of the n committed values contribute one factor. The ordinary two-coefficient pseudonym mask contributes one more. A new signing attempt adds a separate factor under the nonzero numerator and key premises.

| Starting point and test | Rate | [Checked results](../CredProofs/Applied/FullKeyed.lean) |
|---|---|---|
| Prepared holder, before the mask | a^(n+1) | [Rates.preparedRate](../CredProofs/Applied/Rates.lean) |
| Held credential, full report with mask | a^(n+2) | KeyedWidth.report and the explicit guard experiment KeyedWidth.held |
| Fresh signing and range preparation | a^(n+2) | KeyedWidth.issuedRange |
| Fresh signing, preparation and mask | a^(n+3) | KeyedWidth.issuedWithMask |

The general report starts with a valid held credential. Its first stage must use the specified joint law of independent fresh opening coins and holder blinding, with a generating blinding base. The prefix must release exactly on the nonidentity tests. The last stage must release exactly on a nonzero mask point and the verifier must accept each returned packet on support. The first-stage sample may include private data. No recovery of private coins from the visible report is required. The report retains refusals, both component results, the tables and the optional decision. No empty-table assumption enters the rate proof.

The two signing results use the actual six-message signing trial, a selection of n signed positions, the preparation law and the stated pointwise score conditions. These results vary the commitment count. They provide no automatic verifier correctness theorem for other installations. The registered full-report comparison and simulation remain at width two. Exact public simulation retains both freshness conditions. The [concrete range and separate profiles](../CredProofs/Applied/Rates.lean) check their own honest verifiers.

[HolderRelease.complete, atomic and again](../CredProofs/Applied/RegisteredRows.lean) apply to the real typed service. For an account with an issued credential in every populated cell, list membership is equivalent to the corresponding live entry. An uncached registered holder receives one reply with the secret and every credential when the whole list fits. A zero-length list still releases the secret. Insufficient capacity leaves the state unchanged. A retry of a released account returns the same reply with no further row. This is separate from the [pending-signature transition](../CredProofs/Security/Holders/Batch.lean) and from the archived compiled evaluator.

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
| S22 | Interpreted | [FullKeyed](../CredProofs/Applied/FullKeyed.lean) treats the registered two-commitment example. The comparison fixes both prior tables, public simulation uses the required freshness, and the valid held-credential rate is (1−1/r)⁴. KeyedWidth.report supplies the general rate under the conditions above. |
| S23 | Resolved | [RangeExperiment](../CredProofs/Security/Concrete/RangeExperiment.lean) retains both signing attempts, even on first refusal, and one display if both succeed. The real choices agree and fresh simulation is exact. |

For S23 the marker-sensitive distance is the key average of (1−1/r)² · (1−(b_K+1)⁻³)ᵗ for a finite pre-draw cover of prior reply words. A signing stop precedes the nonce and keeps the refusal markers. A simulator timeout has no markers. The proof uses the public count and first-match tally. It makes no claim that every internal step agrees with an archived evaluator. The earlier capped-retry history and the four-entry device application remain with the companion artifact.

## Earlier validation at release-20a2cb0

* [The move](Move.md) has its own control and release commits. The source check matched 46 renames and all 191 changed lines, including two re-export indices. The strict object comparison R1078 failed on 136 generated bodies. The old and new names pair exactly, and all 490 types matched. No exception was added to the comparison.
* R1080 built the post-move tree from empty first-party output. R1081 replayed each of the 453 modules and the three fresh roots. R1104 verified [473 inputs](R5/Inputs1082.sha256).
* R1103 built the parent checkpoint from empty first-party output with pinned external packages cached. R1105 verified 8,969 declarations in 465 modules. R1106, R1107 and R1111 replayed 27 affected modules plus both full proof roots. R1106 matched all [486 parent inputs](R5/Inputs1103.sha256).
* R1123 built the release source, then failed on an inferred variable type in the added audit code. R1124 fixed the type and checked all dependencies. R1126 matched [486 release inputs](R5/Inputs1126.sha256) and verified 8,996 declarations in 465 modules against the three permitted axioms. The statement-only index is the remaining module among the 466 files.
* R1125 replayed the two changed modules and their only downstream index individually and replayed the full concrete proof root from scratch. [ReplayCoverage.tsv](R5/ReplayCoverage.tsv) records the check for every module. The other 463 have identical transitive inputs to their earlier receipts.
* The dependency record at `release-20a2cb0` had 42 checked roots, 203 required occurrences, 14 exact exclusions and 27 prefix exclusions. [The comparison](../Audit/dependencies.py) checks their retention after the recorded moves. [ProofPorts.tsv](ProofPorts.tsv) records 897 source relationships for 775 distinct targets. Several targets draw on more than one earlier argument.
* [Checks.tsv](Checks.tsv) retains successes and failures with timestamps, limits and log digests. The [source checks](../Audit/layers.py) and [anonymity check](../Audit/anonymity.py) run independently of proof replay. The recorded build and replay receipts refer to the unchanged Lean inputs of the earlier release. A new review archive and independent reproduction are outside this checkpoint.

## Diagnostic baseline before CR-8

[ReachabilityFailures.tsv](ReachabilityFailures.tsv) lists failing diagnostic queries on the earlier release at `f08dc65`. These rows are separate from the passing audit. Each path is a shortest first-party path, including references in both types and bodies. The hit count is the number of distinct forbidden constants reachable from a root. Equal-length paths are ordered by declaration name. The compiled concrete index contains 8,996 entries for 8,780 distinct names. Repeated entries have the same direct dependencies.

The 16 core-specific checks reached at least one other profile's prefix. The four shared checks on `NativeRead.qualified`, `DisjointFamily.qualified`, `DateOnly.qualified` and `DisjointJoin.attach` reached none of the profile prefixes or the scheme provider and installation. All three original signing sources and both closed reporter theorems reach a private operation. A reference through a closed game or the type of a theorem does not establish that the public client receives the corresponding data.

The rival tests use the following prefixes under `CredProofs`, also looking through module-private name wrappers. Each profile excludes both other lists.

* PS uses `Schemes.PS`, `Schemes.Relations.ps`, `Schemes.Honest.ps`, `Schemes.Provider.ps`, `Security.Concrete.Ps`, `Security.Concrete.DisjointPs`, `Security.Concrete.Registration.ps`, `Security.Concrete.Registration.PSKeys`, `Security.Concrete.IssuerKeys.ps`, `Security.Honest.PS`, `Applied.Ps`.
* BBS uses `Schemes.BBS`, `Schemes.Relations.bbs`, `Schemes.Relations.messageBase`, `Schemes.Honest.bbs`, `Schemes.Provider.bbs`, `Security.Concrete.Bbs`, `Security.Concrete.DisjointBbs`, `Security.Concrete.Registration.bbs`, `Security.Honest.BBS`, `Security.Issuer.Prepended.on_row`, `Applied.Bbs`.
* Keyed BBS# uses `Schemes.Keyed`, `Schemes.Relations.sharp`, `Schemes.Residuals`, `Schemes.Honest.keyed`, `Schemes.Provider.sharp`, `Security.Concrete.Sharp`, `Security.Concrete.Keyed`, `Security.Concrete.DisjointSharp`, `Security.Concrete.Registration.sharp`, `Security.Honest.Keyed`, `Applied.Keyed`.

The private-operation tests exclude the following exact names under `CredProofs`.

`Schemes.Receipt.key`, `Schemes.Provider.sign`, `Schemes.Provider.publish`, `Schemes.Provider.tests`, `Schemes.Provider.auxiliary`, `Schemes.Provider.win`, `Schemes.Installation.publish`, `Schemes.Installation.issue`, `Schemes.Installation.judge`, `Schemes.Installation.event`, `Schemes.Installation.wins`, `Schemes.PS.issue`, `Schemes.Keyed.issue`, `Schemes.BBS.draw`, `Schemes.BBS.Auxiliary.sign`, `Schemes.BBS.supply`, `Schemes.Relations.sharpCheck`, `Schemes.Residuals.tests`, `Security.Concrete.SharpFrame.judge`, `Security.Concrete.SharpFrame.verify`.
