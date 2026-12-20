# Phase A-2 proposal for the paper-facing Lean modules

**Decision pending the 12-page text.** Keep the four frozen inputs intact. Compare the [Phase 1 paper](https://github.com/AltmannPeter/modular-bbs-paper/tree/ec76278088ecf2f6a0986c2528b18ba7a40ee7fe) with its [precision revision](https://github.com/AltmannPeter/modular-bbs-paper/tree/12fa8a389ce797548e029cf0a4129b085b94c149). Both cite [Track 1](https://github.com/sirosfoundation/mcp/tree/9eb5176600f9ff08523578ba9db107acdc37f48b). The following is a navigation proposal for a future revision. The additional results through `4fba81c6` are local.

## One entry point per section

Use short aliases to the original declarations with their full hypotheses. Keep the provider, family and installation obligations visible at each entry. Keep the full verification target and the focused paper imports separate.

| Proposed module under `Paper/` | Section and contents |
|---|---|
| `Contracts.lean` | IV.A–C. Core, predicate family, installation. Retain the current family game and certification from members. State explicitly which premises belong to each property. |
| `Composition.lean` | V.A–E. Keep completeness, recovery, early issuance, privacy and addition together. Move the current `Models/Independent` projections to V.B alongside `eq:project`. [MatrixFamilyRule](Lib/Socket/Credential/MatrixFamilyRule.lean#L43) gives the two public tapes and their laws. Keep the extra issuance eligibility check in V.C. |
| `SharedOracle.lean` | VI.A ordered persistent execution, VI.B [pair replay](Lib/Socket/Credential/PairReplayContract.lean#L63) and the separate keyed blocks, VI.C adaptive privacy and VI.D interleaved signing. Give VI.D its own entry for [deferred signing](Lib/Socket/Credential/MultiDelay.lean#L87) and [public comparison](Lib/Socket/Credential/MultiRefusal.lean#L39). |
| `Reuse.lean` | VII. Preserve the 20-cell independent-setup matrix. Route VII.A to family edits, VII.B to [OptionalTransfer](Lib/Socket/Credential/OptionalTransfer.lean#L61) with its separate reconstruction obligations, VII.C to replacement under coverage and VII.D to OpeningBit, HiddenFlag, TransferBit and SelectionLimit. |
| `Applications.lean` | VIII.A retain a pointer to the four-entry illustration. VIII.B reuse the [DATE and pseudonym reader](Lib/DeviceBinding/DatePmFamily.lean#L47) and the A0–A2 held-PS results [DATE](Lib/DeviceBinding/DateHeldFinite.lean#L94) and [overlap](Lib/DeviceBinding/TripleHeldFinite.lean#L85). VIII.C–D should lead with Option C and the entries below. Keep earlier single-holder aliases separately labelled. |
| `Audits.lean` | IX. Index four suites covering family readers, held privacy, interleaved recovery and public clients. Keep executable tests under `Audit/`. Include the extra one-call privacy check cited in Appendix E. Keep declaration checks separate from type-and-body dependency walks. |

I–III and X need no artificial theorem roots. Retain appendix links into the same declarations. Rebuild the navigation tables only after the text locks. The current [topic index](Evidence/Topics.tsv) places the independent projection in VI.A and the [attribution aliases](Paper/Applications/Attribution.lean#L23) still lead to earlier single-holder results.

## Proposed VIII.C–D exports

The first column gives proposed names in `Paper.Applications`. Each link names an existing Lean declaration. The sampled results concern the interleaved experiment only.

| Proposed alias | Exact source and scope |
|---|---|
| `psInterleaved`, `ps256`, `psUnsupported` | [afterInterleaved](Lib/DeviceBinding/PSMultiClaims.lean#L51), [afterInterleaved256](Lib/DeviceBinding/PSMultiFixedNonce.lean#L44), [unsupported_all](Lib/DeviceBinding/PSMultiUnfiltered.lean#L49). Preserve the distinction between fresh and unrestricted unsupported acceptance. |
| `sharpFixedSplit`, `sharpSixFixedSplit` | [afterInterleavedSplit](Attribution/KeyedSplit.lean#L72), [afterInterleavedSixSplit](Attribution/KeyedSix.lean#L30). Use [provider_iff](Attribution/KeyedEvents.lean#L74) for the exact union and [five_tests](Attribution/KeyedSplit.lean#L42) for the additive upper bound. |
| `bbsConfigured`, `bbsSampled` | [afterInterleavedDraw](Attribution/BbsSampled.lean#L69) and [afterInterleavedSampled](Attribution/BbsSampled.lean#L97). Show [rebuild](Attribution/BbsRegistration.lean#L70), [one_public_trial](Attribution/BbsScore.lean#L62) and [sampledCost_eq](Attribution/BbsScore.lean#L76) next to the bound. Uniform sampling needs a defined domain at every nonzero key. |
| `sharpSampled`, `sharpSampledSplit` | [afterInterleavedSampled](Attribution/KeyedSampled.lean#L126), [afterInterleavedSampledSplit](Attribution/KeyedSampled.lean#L130). The [public program](Attribution/KeyedProvider.lean#L38) uses the registration at the supplied issuer point. |
| `sharpSixSampled`, `sharpSixSampledSplit` | [afterInterleavedSixSampled](Attribution/KeyedSixSampled.lean#L52), [afterInterleavedSixSampledSplit](Attribution/KeyedSixSampled.lean#L61), [same_sampled](Attribution/KeyedSixSampled.lean#L44) and [sampled_feasible](Attribution/KeyedSixSampled.lean#L72). One holder point and the full encoded vector have to occur together. |

For the three-core table, keep the exact bundled option. A split keyed row scores unlogged authentication, conflicting openings, the DATE exception and two algebraic exceptions on the same returned public report and log. Its tests can overlap. PS and BBS score their local costs on the real prefix. The signing caps remain `s+c`, `s+c+1`, `s+c` and the expected final runs remain `q₂+4`, `q₂+4`, `q₂+9`, respectively for PS, BBS and BBS#. The BBS correction `(3+2c)/r` remains a single charge. Preserve the keyed `c/r` charge. The [new audit](Audit/CheckAttribution.lean#L147) checks the three experiments and their public programs separately.

## Where the library is actually used

[All 1,979 modules](Planning/A2-modules.tsv) have a role for each manuscript. [All 689 link occurrences](Planning/A2-citations.tsv) include the TeX file and line, macro and target. The counts use the active inputs of `main.tex`, excluding comments and unused notes. A direct citation means an explicit proof link. The import counts use [the library edges](Evidence/Imports.tsv), checked against the sources, plus imports of the cited audit scripts and the new audit. A file import alone says nothing about whether a particular theorem needs another theorem.

| Disjoint role | ec762780 | 12fa8a38 |
|---|---:|---:|
| Linked from body, including links repeated in appendices | 95 | 96 |
| Linked only in appendices | 69 | 69 |
| Further imports needed by body | 1,258 | 1,257 |
| Further imports needed by appendices | 404 | 404 |
| Further imports of cited audits | 3 | 6 |
| Further imports of local refinements and their audit | 7 | 7 |
| Companion candidates outside that closure | 143 | 140 |

In `12fa8a38`, [SharpMixReplay](Lib/DeviceBinding/SharpMixReplay.lean#L57) became a direct link and [CheckPSDateDependencies](Audit/Frozen/CheckPSDateDependencies.lean#L280) added three support files. Of the 140 companion candidates, 123 are still imported by the old topic modules and four are reached by existing audit scripts. Keep all files in the reproducible artifact.

* All 90 `PSFour*` and five `CredentialDevice*` modules are companion candidates. Of 19 `FourWallet*` modules, 14 support current body links and [FourWalletSampledRegistration](Lib/DeviceBinding/FourWalletSampledRegistration.lean) supports the sampled extension. Only `FourWalletConsistency`, `FourWalletModel`, `FourWalletSampleResource` and `FourWalletSampledRegistered` lie outside.
* Keep `PSShowClaims` through `PSMultiPublic → PSMultiPort`. Keep `BbsAfterExtra` through `BbsMixClient → BbsMixLive → BbsMixFlag → BbsMixPort → BbsShowResources`. [SharpAfterShows](Lib/DeviceBinding/SharpAfterShows.lean#L71) is explicitly linked at `annexes/privacy.tex:257` for retries and imported via `SharpMixClient → SharpMixRow → SharpMergeSix → SharpShowSix`. These earlier results can leave the headline aliases without moving their source files.

## Three unused-variable warnings

All occur in frozen `Lib/Socket/Proofs/UnforgeT/Adv.lean`. The Track 1 build log reports [Socket.adv_relT](Lib/Socket/Proofs/UnforgeT/Adv.lean#L61) at 61:0, [Socket.adv_collT](Lib/Socket/Proofs/UnforgeT/Adv.lean#L75) at 75:0 and [Socket.adv_brkT](Lib/Socket/Proofs/UnforgeT/Adv.lean#L93) at 93:0. Each warning names `[DecidableEq Chal]` and `[Fintype Chal]`. None comes from a wrapper. Preserve the source and signatures during A-2. Consider dropping the unused parameters only in a separately authorized compatibility change.

## After the section map is locked

Recompute the links, add thin aliases and an explicit Lake target for the refinements, update the evidence index and keep the original full verification target. Check every alias against its intended declaration, all matrix cells and both positive and negative dependency controls. Use the same support files for any later review export. No changes to the paper, existing entry points or original library are part of this proposal.
