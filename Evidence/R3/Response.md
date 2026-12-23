# R3 response · revised statements for independent review

**Decision requested** — review the revised statement surface before choosing a freeze. This is a local candidate on `clean-build`. All 106 propositions elaborate, and the library audit, kernel replay and sanity suite pass. These checks do not prove the propositions or realize the four installations. There is no change to the manuscript, the earlier libraries or the submission pin.

| Input | Revision or evidence |
|---|---|
| Paper | `7b11d99243130e4bed22da44c339080318241b19` and the separate [candidate appendix](../PaperProposals/concrete-algorithms.tex) |
| Pre-review candidate | `099af6fca1f0ae885a5cc99eacf9736b40b17056` |
| Reference used for cited operations | `40fe5d30f05f304a9a5926b826bfc3337ccf9577`, read only, outside the import graph |
| Review inputs | [Request](Request.md), [consolidation](R3-consolidated.md), [A](findings-A.md), [B](findings-B.md), [C](findings-C.md) |
| Registers | [Statements](../Statements.tsv), [declarations](../declarations.tsv), [assumptions](../Assumptions.tsv), [installation obligations](../Obligations.tsv), [origins](../Provenance.tsv) |

## What to review first

1. **IV.C and IV.E.** Compare a supported explanation with recovery of the actual message vector. Check the encoding and public verification premise, the increased budget and the eligibility of the reconstructed simulator.
2. **VII.C–D.** Inspect the delayed reporter and the service it runs. The public image, the signed messages, the multi-holder authorization and the keyed tests are explicit. Realizing the reporter and the eager experiment with each particular installation remains an obligation.
3. **Appendix B.** The rate statements now run concrete signing and showing algorithms. They concern the success event for one fresh attempt. Equality of full transcripts, persistent-table behavior and public simulation require separate arguments.
4. **Linked and interpreted claims.** Check the tree and reply-width readings below. The earlier label classifications in [LabelDelta](../LabelDelta.tsv) are historical. The current [scope](../Labels.tsv) contains 79 of 97 labels, including Appendix A.C.

## Disposition

“Fixed” means corrected in the proposed statement, register or test. “Changed approach” identifies the precise replacement or a limitation. Each proof obligation survives until it is proved. Names below omit the common `CredProofs` prefix.

| Item | Status | Change and review boundary |
|---|---|---|
| F1 | Fixed | `Th.directPrivacy` and `Lem.memberDirect` require the same simulator to have an honest public-parameter marginal through `honestSetup`. |
| F2 | Fixed | `Early.unsupported` tests the absence of an explaining successful row. `Lem.vectorExplains` relates `Def.explains` on encoded rows to existence of a successful recovery under `publicVectors`. The recovery event still tests the complete vector. The encoding is a bijection. The issuance and edit rules carry the public-vector premise. |
| F3 | Fixed | [Admission](../../CredProofs/Model/Admission.lean) indexes monotone eligible classes by budget. `Th.knowledge`, `Th.openings` and `Th.issue` use indexed costs. The two extension rules require prior ≤ final and qualify all programs, binding and losses at the final budget. The signing-call cap remains distinct. |
| F4 | Changed approach | [Attachment](../../CredProofs/Model/Attachment.lean) and `EditRule.instantiate` give actual restriction, wiring, display and simulator laws at a true existing-slot input. `attachPrivacy` requires admissibility of the total reconstruction and returns an admissible simulator. Merely adding a predicate cannot establish an arbitrary admissibility policy or a local accuracy bound. |
| F5 | Fixed | [Multiple](../../CredProofs/Schemes/Multiple.lean) exposes the registered holder point before selection of a vector. It models repeated enrollments, atomic release, the release cache and payment for verification. A funded rejection retains all four reads. The controller receives only the decision bit from that check. |
| F6 | Fixed | `Installation.reporter` is equality with the delayed program. The call-count injection is gone. `Prop.afterShows` concludes both bounds in `x.bounded` from the counted trace. |
| F7 | Fixed | [Provider](../../CredProofs/Schemes/Provider.lean) specifies public signature verification and encoded-vector freshness, or the five keyed tests. `Prop.afterShows` includes the event equivalence on one report, the grouped union bound and the resulting recovery inequality. The report preservation premise and the provider risks still need justification. |
| F8 | Changed approach | The private executor retains the sampled key for oracle calls. `Provider.publish` derives the registered public image. The BBS request sampler sees public data, and the conversion uses the private signing response. The observer never receives that response. `Issuers.linkedSample` and U18–U22 separate the domain and conversion laws from each concrete realization. |
| F9 | Changed approach | [Honest](../../CredProofs/Schemes/Honest.lean), [HonestCores](../../CredProofs/Schemes/HonestCores.lean) and `Native.{psRate,bbsRate,sharpRate,preparedRate}` use the actual empty-table score programs. Auxiliary guard results remain available. U24 requires the live marginal identification and every guard used on that route. |
| F10 | Fixed | `Privacy.onePass` takes a preselected cover of occupied addresses and two fresh independent blindings. Pinning one coordinate for each possible hit and agreement away from contact are local hypotheses. Both the contact probability and the view distance bounded by cover length divided by field size are conclusions. |
| F11 | Fixed | `Service.supplementRun` and `Lem.supplementCap` charge a real auxiliary call before service and halt on refusal. [ServiceTest](../../Audit/Sanity/ServiceTest.lean) exercises the branch. |
| F12 | Fixed | `Ex.visibleFailure` uses the actual added-member construction, retained coverage, zero local error, an exact extended simulation and a visible refusal. `Ex.honestOnly` contrasts the two actual `Knowledge` predicates. The finite visible-failure test checks its marginal. The full extension remains to be proved. |
| F13 | Changed approach | Removed `Layout.commonRecord`. `Native.loggedHolder` ties the encoded holder and vector to one row, preserving the raw-encoding alternative. `Native.dateView` compares reconstruction under different tags and matched decoded replies. |
| F14 | Fixed with explicit scope | Added the supporting entries listed below. The tree formula is interpreted by reference. The two-record application is conditional on actual preparation support, range completeness and the explanation predicate. |
| F15 | Changed approach | [Reachable](../../Audit/Reachable.lean) checks that all 243 scheme declarations occur transitively in the closed statements. The [case map](../../Audit/Sanity/Cases.tsv) identifies finite instances, premise checks and projected conclusions. Small fields and finite controllers exercise actual algorithms. These tests do not instantiate all BLS parameters or discharge all provider hypotheses. |
| F16 | Fixed | The original law is fair because the sampler uses a successor-sized domain. [Coins](../../Audit/Sanity/Coins.lean) includes the explicit equality for true with probability one half. |
| F17 | Fixed | Both registers cover the paper interfaces, including `Paper.Def.*` and `Reuse.cell`. The 20 matrix cases remain reductions of one indexed definition. `Recovery.entries` cites Appendix C. |

### F14 and linked claims

| Source | Statement and boundary |
|---|---|
| IV and Appendix A.C | `Lem.memberComplete` sums selected occurrences. `Lem.bridgeKnowledge` and `Lem.bridgeIssue` give the optional earlier-extractor conversion with its own closure. |
| VI and Appendix D | `Lem.coverage` sets the retained real distance to zero when both inputs are valid for one request and the committed coordinates and auxiliary witnesses agree. |
| VII.B and Appendix C.A | `Native.joint` combines the two readers on the original commitments and retains the DATE exception and opening conflict. `Native.matched` addresses the condition on pseudonym inputs. `Layout.eligible` goes beyond interval arithmetic to conditional support and exclusion for a five-message layout. |
| Appendix B | `Native.preparedRate` concerns an already prepared keyed holder. Signing and a general service history fall outside that expression. |
| VII.C and Appendix C.C | `Prop.afterShows` specializes the PS nonce space to 256 bits. `Recovery.capped` retains the original, allows at most t+1 executions and charges (q+7)/(t+1) once. Residuals require a completed search. This is a law of the stopped observation. |
| V.B and Appendix C.C | `Lem.multiRound` takes the fixed-tape tree result and corrected K′ expression from `Socket.treeExtractionStatementK'` in `Lib/Socket/Statements/TreeK.lean` line 84. The cited proof is `Socket.treeExtractionK'` in `Lib/Socket/Proofs/TreeM/Full.lean` line 34. G04 is **linked, not stated in the paper**. The formula question stays open. |
| V.B | G05 includes the original reply in the incompatible set. The partner search excludes it. With one word, the alternative width zero allows a miss of one against a proposed bound of zero. The [C17 test](../../Audit/Sanity/Attribution.lean) checks that distinction. |

[Linked.tsv](Linked.tsv) indexes 466 source locators, 385 active and 81 inactive. Two active paths in `applications.tex` lines 237 and 239 point to the wrong directory. The cited lines are in `Attribution/KeyedEvents.lean` line 74 and `Attribution/KeyedSplit.lean` line 42. These paths were reported to the review coordinator. A locator verifies source availability only. It does not certify equivalence of results.

### Candidate appendix only

| Item | Status | Change |
|---|---|---|
| A1 | Fixed | The BBS profile describes its additional nonzero filters and charges refusals separately from use of the draft verification equation. |
| A2 | Fixed | The explicit scalar count is 2 + n_C + (8 + n_C) + t = 14 + 3t. The paper's 16 + 3t allowance has two spare slots. The wide challenge is separate. |
| A3 | Fixed | Fresh logical replies are uniform 384-bit words, decoded modulo the scalar order r. Repeats return the recorded word. The maximum fiber has size ⌈2³⁸⁴/r⌉. |
| A4 | Fixed | The keyed issuer scalar must be nonzero. Its base and the holder base are distinct and nonzero. |
| A5 | Fixed | Enrollment, the order of choices, atomic release and the verification service are explicit. Rejection preserves paid writes. |

## Declaration changes and tests

[DeclarationDelta.tsv](DeclarationDelta.tsv) covers 228 names relative to the pre-review source. The inventory grew from 673 to 802 declarations. There are 160 additions, 31 removals, 36 edited blocks and one relocation. Of these, the paper layer adds 20 supporting statements, removes `Layout.commonRecord`, changes 16 supporting blocks and changes four named blocks. These hashes compare source blocks. For review, include any changed inputs a syntactically unchanged statement uses.

| Named block | Negative test |
|---|---|
| `Th.directPrivacy` | [Hidden](../../Audit/Sanity/Hidden.lean) removes the hiding allowance. |
| `Th.knowledge` | [ReaderDrops](../../Audit/Sanity/ReaderDrops.lean) uses the defective checker at an uncovered adversarial input. |
| `Th.issue` | [ReaderDrops](../../Audit/Sanity/ReaderDrops.lean) omits the forgery term. |
| `Prop.afterShows` | [Attribution](../../Audit/Sanity/Attribution.lean) omits random order. The empty search gives miss one against an allowance of three quarters. |

The paper layer contains 17 named and 89 supporting closed propositions plus 21 interfaces. The case map has 106 positive checks and 16 primary negative checks, including all 15 named results with a removable premise. `Prop.bit` and `Prop.flag` are constructive examples. The singleton-width probe is additional. See [the sanity guide](../../Audit/Sanity/README.md) for what each kind of check establishes.

## Validation and controls

The [input manifest](ValidationInputs.sha256) matches 138 local files against the validation copy. Its SHA-256 is `f5b5467b1cc7ad51cad2c1db77114ed637cb9c712c304f1207639f5513b2fcf9`. Receipts, exit codes, resource limits and log hashes are in [Checks.tsv](../Checks.tsv). The commands used the pinned dependencies. The build reused existing outputs. Fresh replay was run separately.

| Run | Outcome |
|---|---|
| R332 | **Control failed.** The default compiler configuration generated `CredProofs.Schemes.Multiple.Answer.ctorIdx._impl`. The unmodified trust rule rejected it as unsafe. |
| R333 | **Passed.** Library build and audit covered 82 modules, 2,630 compiled declarations, 18,529 first-party references, 243 reachable scheme declarations, 13 package pins and 284 provenance rows. |
| R334 | **Passed.** All 82 individual kernel replays and full `leanchecker --fresh CredProofs` completed in 372 seconds in total. |
| R335 | **Passed.** 311 stored declarations across 23 test modules, plus 25 finite checks. |
| R336 | **Control compiled.** Identical revised sources with the old Lake configuration give the default-helper baseline for the next comparisons. |
| R337–R338 | **Both strict all-declaration comparisons exited 1.** All 802 source declarations, including all 127 paper entries, agree exactly across compiler settings. Differences are confined to generated declarations. |

The [Lake configuration](../../lakefile.toml) disables `genCtorIdx` for the library alone. The opening trust check in [Audit/Surface.lean](../../Audit/Surface.lean) is byte-identical to the one at 099af6f, with SHA-256 `519ae483495c80a18de01c3a7c4fb0d88b748922811b51609847cfb1f0821b05` for the block beginning with `open Lean in` and ending at its final newline. It rejects unsafe declarations and local axioms and permits only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

The [comparison](../../Audit/CompareTypes.lean) checks level parameters, types and available bodies using strict expression equality. [GeneratedDelta.tsv](GeneratedDelta.tsv) lists all 524 affected generated names. There were 116 default-only helpers, four marked unsafe, and no new-only names. Of 2,630 shared declarations, 294 generated types and 204 regular values differ. Including opaque bodies adds 204 more body differences. These categories overlap. This is an expected toolchain consequence and stays visible as a failed strict diagnostic. The equality result compares the same R3 sources under the two settings. It makes no claim of definitional equality with 099af6f.

## Handoff

Give the independent reviewer the paper, candidate appendix, current statement closure and source mappings. The [review guide](../../Guide/Review.md) specifies the separation of review material. The [R4 planning snapshot](../R4/README.md) predates this revision. No general proof work or statement freeze has begun. Any change to the statement surface after review requires a separate decision.
