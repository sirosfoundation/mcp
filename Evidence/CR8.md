# CR-8 · Separate registrations and public programs

This local review follows paper `e7bf6611886bc1edf741c93a504858180bcf208f`. The source map starts at the evidence-only commit `e6f8c5e0a9d2799ff9ac4a52c249f216ec85ed5c`. Both local tags `freeze-e7bf661-cr8` and `release-e7bf661` identify the checked tree. The first names the statement manifest and the second the evidence package. The earlier tags `freeze-20a2cb0-cr7` and `release-20a2cb0` retain the old closed registration. No paper source or citation changed.

## What changed mathematically

The old dispatch contained three implementations. Selecting one branch still left all three sets of constants in the compiled definition. The [baseline paths](ReachabilityFailures.tsv) reproduce the problem on the earlier release. The new [Provider](../CredProofs/Schemes/Provider.lean) is a record of operations. PS, BBS and keyed BBS# each supply their own setup test, order, publication map, signing law, readiness, auxiliary law, supply condition and scoring alternatives.

Only [Paper.Prop.afterShows](../CredProofs/Paper/Concrete/Attribution.lean) changes among the existing paper propositions. The reviewed addition before the positive-order premise is

```lean
x.registration.Decomposes →
```

[Decomposes](../CredProofs/Schemes/Provider.lean) describes the optional auxiliary row. For each eligible input the first case samples no row. The second case is specific to the BBS profile. It exposes a ticket law and one attempt, with refusal at most 2/r on each supported ticket, contact with a fixed output at most 1/r and preservation of the winning test on success outside contact. [Prepended.loss](../CredProofs/Security/Issuer/Prepended.lean) derives the combined allowance. There is no assumed bound on the final presentation experiment.

| Earlier branch | Statement in the new manifest | Unconditional proof | Applied row |
|---|---|---|---|
| PS | [Provider.psDecomposes](../CredProofs/Schemes/Registration/Ps.lean) | [PsRegistration.realized](../CredProofs/Security/Issuer/PsRegistration.lean) | ps |
| BBS | [Provider.bbsDecomposes](../CredProofs/Schemes/Registration/Bbs.lean) | [BbsRegistration.realized](../CredProofs/Security/Issuer/BbsRegistration.lean) | bbs |
| Keyed BBS# | [Provider.sharpDecomposes](../CredProofs/Schemes/Registration/Keyed.lean) | [KeyedRegistration.realized](../CredProofs/Security/Issuer/KeyedRegistration.lean) | keyed, multiple |

On the image of the earlier constructors the new theorem together with these unconditional results gives the same claim in both directions. Each old constructor determines the new branch with the same arguments. [CR8Equivalence](../Audit/CR8Equivalence.lean) checks all eight operations and the resulting win predicate by reflexivity for each branch. The source check compares its copied old dispatch to the pre-change text. Applying the new theorem uses the matching unconditional proof. In the reverse direction, restrict to such a constructor and use the old result, which already gives the conclusion without the extra premise. This is a mathematical argument on the constructor image. The machine checks establish the 27 equalities, the three discharge proofs and the actual applications. There is no claim of an inverse on arbitrary records.

The four [RegisteredRows](../CredProofs/Applied/RegisteredRows.lean) statements and their proofs are byte-identical to the earlier file. They belong to the application layer, outside the statement manifest. Each installed proof reaches its matching discharge and the generic loss theorem. No new caller premise or numerical charge is introduced for these four rows. The [projection check](../Audit/CR8Projection.lean) verifies the keyed honest tuple change by definitional equality.

### Source and paper anchors

* `prop:after-shows`, `eq:interleaved-main`, `tab:three-cores` and `app:after-shows` use the new generic premise and three unconditional discharges. They preserve the original scoring alternatives and matching of the keyed holder and vector in one record.
* `sec:overlap`, `sec:keyed`, `app:cores`, `app:disjoint` and `app:recovery` use the reorganized core algebra, shared reader and public programs. Their paper equations and wording are unchanged. See [the full 396-occurrence map](ProofLinks.tsv) and the [63 flagged entries](LinkReview.tsv).
* [Source moves](CR8Moves.tsv) give the old and new names, locations and source hashes for 33 declarations. [Additional provenance](CR8Provenance.tsv) includes those moves and the program and discharge changes. [Statement provenance](Provenance.tsv) and [proof sources](ProofPorts.tsv) retain the earlier literature and library links. The original code is never imported.
* The approved v2 proposal had digest `8c0dbfd8b8c92696e556a50f623a3f765b40b341786f32729bfc949427dd89b8`. The final tree also separates BBS supply into its own module, retains neutral relations and uses explicit tuple projections in the keyed implementation. [The manifest](Statements-CR8.sha256) has SHA-256 `b734e58faaca318ecf4070d6d65ab1bfd692ca84520f59d6b0b9377c16f4b60b`. [The original manifest](Statements.sha256) stays byte-identical. The checker verifies both digests and regenerates the new expression inventory.
* [The exact delta](CR8Delta.tsv) covers 119 names, including generated declarations. There are 22 removals, 19 additions, 17 changes of module only, 3 of module and value, 21 of module, type and value, 17 of type and value and 20 of value only. These are expression comparisons. A source rename check alone cannot establish identity of all generated terms.
* [Reachability](../Audit/Reachable.lean) checks 239 concrete declarations from the paper roots and ten more from the three registration statements. The latter are `Profile.keyed`, `BBS.generatorRelation`, `BBS.coincidence`, `BBS.keyException`, the three constructors and their three decomposition propositions. The check rejects a change to this split or a missing declaration.

## Dependency claims

[Reuse.lean](../Audit/Reuse.lean) follows references in elaborated types and values, including proofs and generated constants. [Dependencies.tsv](Dependencies.tsv) records 3,069 rows across 71 distinct declaration roots and three aggregate groups. The 42 original closure checks, 38 boundary checks and 25 positive link checks overlap. There are 267 required references and 2,697 exclusions, comprising 734 exact names, 995 declaration prefixes and 968 module prefixes. The previous positive requirements and 41 exclusions are retained after translating recorded moves. Of those exclusions, 27 forbid direct PS privacy dependencies for `HeldReuse.date`, `HeldReuse.polynomial` and `TaggedReuse.tagged`. The deliberate comparison `TwoWallets.example_pair` is separate and must use both sides.

| Group | Seed names | Reached | Other checked cores reached |
|---|---:|---:|---:|
| PS | 388 | 2,322 | 0 |
| BBS | 279 | 2,152 | 0 |
| Keyed BBS# | 651 | 2,527 | 0 |

The rule seeds all entries matching the declared core name or module prefixes, including private names. Each group excludes the other two sets of prefixes in symbols and resolved module owners. The same test applies to 16 selected profile roots. Four shared proofs (`NativeRead.qualified`, `DateOnly.qualified`, `DisjointFamily.qualified`, `DisjointJoin.attach`) exclude all three groups, the registration and installation.

[CoreInventory.tsv](CoreInventory.tsv) lists all 1,318 seeds, including declarations with no direct same-group input distinct from themselves. Such leaves include the profile primitives, packet shapes, key types, specialized admission adapters and compiler-generated terms. Shared algebra, vector and masking operations now live in neutral modules. [DuplicateEmissions.tsv](DuplicateEmissions.tsv) records all 93 names emitted by more than one module. The neutral equation `CredProofs.possible.eq_1` is emitted in 13 modules, including `BBSPoints`. Lean resolves it to `Security.Honest.Mask` in this environment. It is the only seed seen by another group because of duplicate emission. No rival owner is reached. The neutral `NativePair.commits_unfold` has five verified source uses. Its reflexive proof can disappear during elaboration, so there is no claim of five kernel references.

### Public programs

All names below have prefix `CredProofs.Security.Concrete`. Each of the 15 roots excludes the same 48 private operations enumerated in the raw audit and [dependency table](Dependencies.tsv).

| Root or roots | Why checked |
|---|---|
| `IssuePrefix.query`, `IssuePrefix.client` | Handle one query or an adaptive plan with the supplied signing capability, counters, refusals and cached replies. |
| `SignedPrefix.admitted`, `SignedPrefix.public_run` | Apply an admission test and expose the execution identity using only the supplied capability. |
| `SignedPrefix.ps`, `SignedPrefix.bbs`, `SignedPrefix.keyed` | Specialize the signing interface to each public key, request and response type. |
| `PublicPost.port`, `PublicPost.submit` | Form a public replay interface and submit a candidate from the public key, wallet state and table. |
| `PublicSend.submit`, `SharpSend.submit` | Install the public and designated-verifier variants. The keyed program includes all four collection reads and the public slot checks. |
| `Delivery.send`, `Slots.compute` | Execute the unscored send and replay computation used in the reduction. |
| `SharpAudit.output`, `PublicScore.output` | Encode the two forms of report before challenger scoring. |

[SignedPrefix](../CredProofs/Security/Concrete/SignedPrefix.lean) proves `ps_run`, `bbs_run` and `keyed_run` against the real guarded signing processes. [PublicSend.installed](../CredProofs/Security/Concrete/PublicSend.lean) and [SharpSend.installed](../CredProofs/Security/Concrete/SharpSend.lean) identify the actual send law, including nonce, original packet, trace, table and optional report. The public programs take supplied capabilities. The audit checks references to the listed first-party constants. It gives no general information-flow theorem for arbitrary values or closures supplied as inputs.

The closed `Applied.PublicAttribution.reporter` and `unfiltered` statements necessarily refer to issuer scoring. Positive checks require both to reach the actual send, keyed installation and judge. The private-operation exclusions apply to the programs on the public side. Claiming that the closed experiments contain no private code would be incorrect.

## Validation

[Receipts](CR8Checks.tsv) cover all executed local jobs from R1128 through R1177, with digest, exit status, runtime and memory limit. R1131 did not execute. Two incomplete capped runs reported exit zero without completing and are recorded as incomplete. R1156 had a shell wait failure. R1162 caught a generated cross-core equation. R1173 and R1174 rejected stale label and decision files in the audit staging copy. The unmodified checks passed after synchronizing all files. Earlier failures are retained.

* R1169 rebuilt the project in fresh project output with the pinned external dependency cache. Its [484 checked build inputs](CR8Inputs.sha256) include the 479 modules under `CredProofs/`, root, three configuration files and audit driver. This was a local clean project build. Independent clean-machine reproduction remains separate.
* R1171 replayed each of the 479 modules individually. R1172 replayed `CredProofs`, `CredProofs.Results.VII` and `CredProofs.Results.Concrete` with `--fresh`.
* R1175 checked 87 statement modules, 2,630 kernel type/body pairs, 110 registered propositions and 110 proofs, 17 headline aliases, 21 interfaces and 20 reduced cases. The concrete root covers 9,017 declaration entries for 8,802 distinct names across 478 modules. The separate statement index accounts for the remaining module. The allowed axioms remain `propext`, `Classical.choice` and `Quot.sound`. The sanity suite checks 110 positive cases, 16 primary drops and the extra singleton test. Examples exercise specific premises or conclusions.
* R1176 exported actual owners. R1177 checked the tables and the distribution for identity markers. The source cross-check matches all 268 distinct mapped declarations, 775 proof provenance targets and 290 definition provenance targets to their current modules and source lines. The exact expression inventory and dependency rules remain independent of these source checks.

For a Git checkout with the evidence-recut ancestor available, run the usual [checks](../README.md) and these comparisons. Save the audit output outside the checkout.

```sh
python3 Audit/CR8Moves.py
lake exe audit > ../audit.log
python3 Audit/dependencies.py ../audit.log
lake env lean -j4 -DwarningAsError=true Audit/Inventory.lean > ../owners.tsv
python3 Audit/inventory.py ../owners.tsv
python3 Audit/anonymity.py
```
