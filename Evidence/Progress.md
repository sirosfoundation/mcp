# Paper proof progress

## CR-9 · Paper 7389141e

| Step | Evidence | Result |
|---|---|---|
| 1 of 5 | [Statement review](CR9.md) | 15 example declarations and one closed proposition, all 2,630 previous kernel pairs preserved |
| 2 of 5 | [One-slot separation](../CredProofs/Theory/Reuse/Separation.lean#L190) | A fixed writer succeeds at every setup and every reader misses with probability one |
| 3 of 5 | [Clean project build](CR9Checks.tsv) | R1183 passed, 7,741 jobs with pinned external packages cached |
| 4 of 5 | [Replay, registry and dependencies](CR9Checks.tsv) | 480 modules, three fresh roots, 111 proofs, 17 aliases and 3,069 dependency rows checked |
| 5 of 5 | [Release record](CR9.md) | 396 paper references, L077 and L330 repointed, local tag `release-7389141` |

## Earlier review · CR-8

The [CR-8 record](CR8.md) describes the local review for paper `e7bf661`. The two local tags identify the statement manifest and release package. Counts in the [index](Proofs.tsv) exclude 21 interfaces. The earlier [CR-7 record](Freeze.md) and [receipts](Checks.tsv) identify the preceding results.

| Step | Evidence | Result |
|---|---|---|
| 1 of 5 | Original dependency paths and paper comparison | 21 failures preserved, 396 references recut |
| 2 of 5 | CR-8 statement manifest and registration agreement | 87 modules, 27 pointwise comparisons, four unchanged row texts |
| 3 of 5 | Separate public programs and shared proof helpers | 33 source moves, three registration discharges |
| 4 of 5 | [Build and replay](CR8Checks.tsv) | R1169, R1171 and R1172 passed, 479 modules and three fresh roots |
| 5 of 5 | [Dependency audit](Dependencies.tsv) and [emission inventory](DuplicateEmissions.tsv) | R1175 and R1176 passed, 71 named roots and three aggregate groups |

| Package | Proved | Named results | Earlier receipts |
|---|---:|---:|---|
| IV and B | 34/34 | 5/5 | R456–458 |
| VI and E | 23/23 | 7/7 | R485–486, R488 |
| V and D | 13/13 | 4/4 | R540–542 |
| VII and C | 37/37 | 1/1 | R663–665 |
| VII registration support | 3/3 | — | R1175 |
| Total | 110/110 | 17/17 | |

Completeness now partitions rejection by the first failure. The proof applies the two bounds conditional on reaching their stages and separately recovers these hypotheses from pointwise bounds. It also covers prefixes of probability zero.

Proofs for all conjuncts in 20/20 [matrix entries](Matrix.tsv). Each entry retains its own premises, including renewed qualification of surviving readers after removal.

## Concrete results

Read the [realization table](R5/Realizations.tsv) for U18–U33 and the [claims and limits](R5/Realizations.md) for the four services, six replay profiles, costs and observation laws. These are separate applications of the registered propositions. The dated checkpoints below preserve the open questions at each stage.

## Attribution after earlier shows

| Check | Stage | Targeted receipts |
|---|---|---|
| Prior table, accounting and issuer comparison | Checked under stage premises | R613–624 |
| One credential per slot, all three profiles | Stage proved | R630–634 |
| Multiple credentials, budget on stopped batches and cached releases | Checked | R637, R640, R642 |
| Multiple credentials, eager path and four verifier reads | Checked | R644–645, R647 |
| Multiple credentials, replace displays using the actual journal | Checked | R649, R651 |
| Multiple credentials, defer signing until first release | Checked, including partial refusals on release | R654–655, R657, R659–660, R662 |
| End-to-end conditional theorem | Passed, including fresh replay | R663–665 |
| Realizations U18–U33 | See the current [per-item record](R5/Realizations.tsv) | R681 onward |

The rates and replay calculations are complete. Each realization requires its own algorithms and discharges. The 107 earlier statements alone give no assurance that all the installation hypotheses hold.

## Concrete obligations at the first realization checkpoint

All names below have prefix CredProofs.Security.Concrete. [Concrete](../CredProofs/Results/Concrete.lean) imports the proofs under one root. The immutable [obligation inventory](Obligations.tsv) describes the work outstanding when the statements were fixed. Use this table for its subsequent status.

| Scope | Checked | Still needed |
|---|---|---|
| U18 | Supplier.supplied and auxiliary, PublicService.bbsLaw | Apply to the live BBS installation. |
| U19–22 and U25 | Four.support_read, Verify.funded, Verify.reads and Repeat.exercise include the funded rejection writes. | Complete installed clients, replay and provider reductions. |
| U23 | Native reconciliation and position facts in VII | Connect actual addresses and signed slots. |
| U24 | HonestRates.preparation and Three.common at the BLS order for range only and disjoint pseudonym. The common vector precedes the nonce and callback choices. | Identify the corresponding live presentation laws. |
| U26–27 | Conditional VII results | Held credential and local simulation installations. |
| U28–29 | IssuerKeys.keyLaw, psRegistration, ReadyService, PublicService and Readiness prove the public coins and the conditional signature laws. | Join to the actual display laws and controllers. |
| U30–31 | BbsLive.sampled and fixed give positive issuance on a ready overlapping record. | Complete at this scope. |
| U32 | SharpLive.sampled gives positive registration, actual signing and the matching live slot. | Complete at this scope. |
| U33 | MultipleLive.sampled gives two live signatures at one previously published holder point with two different dates. Verify and Repeat cover the four-read action. | SharpTwo.sampled and SharpTwo.exercise give consecutive releases and the actual judge. Complete at this scope. |

R724 audited 5,078 declarations in 283 modules. R725 replayed all 26 additions and matched [301 inputs](R5/ConcreteInputs.sha256). The previous 176 proof modules retain their R680 receipt. The changes to the proof layer add one import-only module listing the exact field and primality dependencies. The statement layer and trust policy are unchanged. Only the three standard axioms are permitted. These results concern typed groups over the BLS scalar field under the stated group and pairing conditions.

R735–736 checked the [two-record example](R5/Inputs735.sha256) in the same typed game. The two dates differ. For each nonce pair and any starting table there are supported successful displays with table handoff and a successful repeat check. A zero first credential point fails the actual judge. The funded exercise retains the writes on that rejection. This is a support result. The success rate and the simulation under the same observations require separate arguments.

## Keyed realization and public report

| Work | Evidence | Open |
|---|---|---|
| U21–23, U25 | AppliedReplay.keyed, KeyedApplication.attribution and PublicAttribution.unfiltered join the actual holder, validity, DATE and pseudonym replies to the submitted packet. PublicRuns.publicRuns covers the public charge. | The provider must cover the actual reported event. |
| U27–29, keyed | SharpCheck.passes on release, SharpPrior.service on prior cells, SharpMounted.shows on the live service and KeyedLaw.keyLaw on any supported issuer law. | The five tests and their advantages remain visible. |
| Public installations | The previously checked signer laws, honest rates and examples remain available. Triad.address covers the three typed addresses. | Live views, shared-oracle comparison, replay and attribution for PS and BBS. |

R782 built the initial modules. The source audit rejected two local recursion-limit overrides and a premise name. The local revision uses the default limit and an unambiguous premise name. Its static boundary check passed. R784 did not run. R785–842 were development checks against the earlier dependencies. After approval, R843 checked the two corrected modules directly. R844 passed the combined audit of 6,046 declarations in 334 modules. R845 replayed all 46 modules added or changed since R735. The [352 proof build inputs](R5/Inputs844.sha256) agreed byte for byte. The port register has 638 source links for 559 destinations. A separate change request governs the public BBS score.

## Statement change 7

The pre-change keyed checkpoint remains at 3bc5fb694b49c6d0505875e59765094a8d318895. That checkpoint used [the CR-7 manifest](Statements.sha256). The BBS exception tests do not name a prospective new authentication. Prepended.loss uses the optional candidate supplied by the revised rule and treats each exception independently of the signing log. R848 passed the nonempty-log cases. R851–854 checked the rebased build, all three revised proof modules and a fresh replay of Results.Concrete. All [352 inputs](R5/Inputs853.sha256) agreed. The two keyed rows and the 107 registered propositions remain checked. The public installations are still in progress.

## Public issuance applications

| Scope | Checked | Remaining |
|---|---|---|
| U18, U20 | BbsApplication.afterDraw uses the real supplier, the two exceptions and the fresh authentication score at each nonzero key law. The pre-switch candidate is absent on exceptions. | Issuer and local advantages remain symbolic. |
| U19 | PsApplication.afterDraw and sampled use the PS issuer, signature and native score without a BBS premise. | Direct single-request comparison and held transfer are separate results. |
| U23–25 | PublicSlots.complete and RegisteredReplay.bound join the real predicates and original challenge words. ThreeReads.settled preserves zero, two or three reads. | The online attribution examples use the overlap layout. The disjoint layout needs its own concrete reader comparison. |
| U27–29 | PublicGame.identity, PublicMounted.shows and PublicCase.registered apply the actual guards and issued records. BbsDisplay.prior and PsDisplay.prior preserve real responses, including on refusal. | The earlier keyed rows are unchanged. Public comparisons for held records and fuller observations remain separate. |

The BBS presentation uses the two unit draws in the pinned experiment. The signing exponent remains a full-field draw with explicit refusal. PS tests its pseudonym mask before issuing any display query. R897 passed the combined audit of 6,550 declarations in 363 modules. R898 replayed all 30 new or revised modules and matched [381 inputs](R5/Inputs897.sha256). The port register has 690 source links for 600 destinations. The approval and presentation history of the frozen statements is unchanged.

## Disjoint recovery and held transfer

| Scope | Checked | Remaining |
|---|---|---|
| U23–25 | DisjointPs, DisjointBbs and DisjointSharp use the same DisjointFamily.qualified and DisjointJoin.attach at DATE position 1 and PM positions 2 and 3. | The disjoint results consume compatible evidence for the original submission. The live issuer bounds concern overlap. |
| U26 | TaggedReuse.tagged, HeldReuse.date and HeldReuse.polynomial use one PS issuance, adaptive reads, nonce-specific covers across digests and fresh openings. The joint history includes refusals, both snapshots and the optional decision. | The linked BBS pair and nonzero numerator qualify the auxiliary comparison only. The PS simulator takes neither. |
| U27 | The shared reconstruction and marked-wallet laws are checked. | Direct, two-record and fuller keyed observations need separate instantiations. |

R951 passed the 107-statement audit with 7,033 declarations in 390 proof modules. Audit/Reuse.lean checks both held proofs for the BBS whole-view argument and optional projection, excluding the direct PS route, and checks all three disjoint readers. R952 stopped before replay on expansion of the input count in the job launcher. R953 replayed all 28 changed modules and matched [409 inputs](R5/Inputs951.sha256). The port register has 728 links for 620 destinations.

## Public statement refinement

| Scope | Checked | Remaining |
|---|---|---|
| U26 | TaggedReuse.tagged, adaptive and HeldReuse.date, polynomial now construct the BBS comparison internally. The hypotheses on the held sessions concern only the PS registration, the record and the observer. | AuxiliaryIssuer.existsBoth gives a proof-only choice of related generators. It grants no authentication or binding guarantee for those generators. |
| U27, S12 | DirectPs.fixed and averaged give the direct occupied-cell bound. The simulator samples the public marginal. | A common numerical bound before the draw is required for averaging. |
| U27, S13 | TwoWallets.averaged charges the prior and the missing output once. PsExamples.same and example_pair give exact agreement from empty and an admitted pair with different dates. | The keyed fuller report is separate. |

R970 passed the aggregate audit of 7,130 declarations in 399 proof modules. All seven dependency checks passed, including the new internal auxiliary construction for both histories, the fixed call and the two-record comparison. R971 replayed 12 changed modules and matched [418 inputs](R5/Inputs970.sha256). The port register has 741 links for 630 destinations.

## Sampled rows and the two keyed observations

| Scope | Result | Remaining |
|---|---|---|
| U27 | FullKeyed.two compares two real holders at any common initial tables. FullKeyed.public_exact uses its two freshness premises. FullKeyed.acceptance gives the exact success rate at two commitments. SharpSnapshots retains both snapshots, with the prior charge or exact equality from empty. | The earlier retry simulator is outside this proof. |
| U29 | RegisteredRows.ps, bbs, keyed and multiple fix each public experiment, issuer law and reporter. Each reaches the same after-shows theorem and native reader in the checked dependency graph. | The probability of each specified residual test remains a parameter. |
| U25 | The live three- and four-role games cover the overlapping layout. | Check the separate Appendix D replay specializations for the range and the disjoint suite. |

R995 passed the audit of 7,430 declarations in 412 modules and all 13 dependency checks. R996 passed all 14 changed module replays and a fresh replay of Results.Concrete. All [431 inputs](R5/Inputs995.sha256) agreed. The port register has 774 links for 658 destinations.

## R6 · final application checks

| Step | Evidence | Result |
|---|---|---|
| 1 of 3 | DATE-only recovery | Sampled public and keyed issuers, exact successful rows, signer caps and timeout observation. The keyed public search has four separate scores. |
| 2 of 3 | Disjoint recovery | Three-commitment digests, signed seed positions 2 and 3, sampled public and fixed keyed issuers. The keyed bound charges one event. |
| 3 of 3 | Integration | [Applications](R5/Realizations.md), [91 theorem locations](R5/Realizations.tsv), [checked inputs](R5/Inputs1031.sha256) and [receipts](Checks.tsv). |

R1030 compiled the full tree. Its additional dependency audit rejected the BBS DATE route because the signing proof referred to the three-slot verifier, making the PM checker reachable. The issuer lemma now returns signature validity directly. The keyed DATE adapter states its two credential tests separately. KeyedDate.same_checks proves equality with the corresponding four-role tests and issuance predicate. The DATE reader requires no PM proof, challenge word or PM oracle read. Its internal adapter retains inert fields for the shared credential algebra.

R1031 passed the unchanged dependency audit for 20 endpoints with 122 required and 39 excluded dependencies. The registry checks covered 107 propositions and 17 headline aliases. The aggregate axiom check covered 7,927 declarations in 432 imported modules. Only the three standard axioms are permitted. R1032 replayed all 22 changed modules since R995 and the entire Results.Concrete root afresh. All 451 inputs agreed. The port index records 807 source links for 688 destinations.

The paper, older editions and statement freeze remain unchanged. No executable implementation, citation migration, export or release rebuild is included.

## Appendix parity and release preparation

| Step | Check | Status |
|---|---|---|
| 1 of 5 | Five-attribute eligibility | R1040 and R1044 passed the honest law, original joint bound and the five-attribute example. |
| 2 of 5 | Two-request keyed simulation | R1063 passed the two-request law, empty-table simulation and exact visible timeout distance. |
| 3 of 5 | Four scoped rows | R1065 verified the zero-cover PS equality. R1068–69 verified the bounded search law and all four stopped reductions. |
| 4 of 5 | Thin proof indices and anonymity | Clean project build passed. Source comparison matched 191 changed lines. R1078 failed on generated notation bodies. R1081 passed all 453 individual and three fresh root replays for the move. R1103, R1105–07 passed the final clean build, audit, dependency checks and fresh proof roots. |
| 5 of 5 | Paper link map | R1091 and R1095 checked growing suites with the same sibling samplers. R1092 checked the raw equality and collision bounds. R1102 checked the exact single-slot entitlement history. R1110 confirmed 259 declarations for 368 links. The [release record](Release.md) now includes the third round of link review below. |


## Local release for paper 20a2cb0

| Step | Result |
|---|---|
| 1 of 3 | R1120 checked general keyed acceptance for a held credential, the mask and fresh signing separately. R1122 checked all live credentials, the credit limit and cached replies. |
| 2 of 3 | The [map](ProofLinks.tsv) covers 396 active links, including the 24 audit references. R1127 checked the module of each of the 268 distinct current declaration names. |
| 3 of 3 | R1125 passed the individual and fresh concrete replay. R1126 matched 486 inputs, all 107 statements, 17 aliases and 42 dependency roots. See [the release record](Release.md) for precise scope. |
