# Evidence and reproducibility

## Snapshot

The original library comes from [MCP 20fd9425](https://github.com/sirosfoundation/mcp/tree/20fd94251ffa9ac9361bc273da7a7e28d602b9f1/etsi-ts-1194762/lean). The 100 additional library modules and 16 focused tests come from [Option C](https://github.com/sirosfoundation/mcp/tree/4965dc1bc22de8162daad35fabd3540abf41288d). The navigation index corresponds to manuscript snapshot `a2f52645636ef8c394b4b9905e137416c7162019`.

[Verification.lean](../Verification.lean) also loads the [sampled-issuer proofs](https://github.com/sirosfoundation/mcp/tree/235c2ba2ffbe113eb4aae79d6b8e7974099280ed/Attribution) and [holder and verification extensions](https://github.com/sirosfoundation/mcp/tree/3ddf8318a4fcbfe00ee5e48b8600d9da179a5214). Their 35 modules enter through `Attribution.BbsScore`, `Attribution.KeyedSixSampled` and `Verify.Example`. The latter imports the full holder schedule.

| File | Meaning |
|---|---|
| [Claims.tsv](Claims.tsv) | 629 distinct manuscript declarations with their historical classifications, followed by 23 supplemental theorem locations from 18 Appendix E modules. IDs beginning with I are indexed entries. E identifies a supplemental location. |
| [EntryPoints.tsv](EntryPoints.tsv) | 59 paper-facing references, exact source names and links to the claim IDs. |
| [Topics.tsv](Topics.tsv) | Reading order and number of checked references for each topic. |
| [Matrix.tsv](Matrix.tsv) | One row per change and property. The Lean index checks all 20 reference and route assignments. Cost mnemonics and short conditions are explained in the [paper map](../PAPER-MAP.md). |
| [Controls.tsv](Controls.tsv) | Each dependency script, direction, declaration and occurrence count. A declaration can be required by one route and excluded from another. Inspect the script for the corresponding roots. |
| [OptionC.tsv](OptionC.tsv) | All 285 distinct declaration names in the eight named extension scripts. |
| [PaperModules.txt](PaperModules.txt) | The paper modules used by the compiled-environment comparison. |
| [Modules.txt](Modules.txt) | The 1,979 modules under `Lib/`. [TheoryModules.txt](TheoryModules.txt) and [IndexedModules.txt](IndexedModules.txt) give the smaller import closures. |
| [ExtensionModules.txt](ExtensionModules.txt) | 12 attribution modules, 11 holder modules and 12 verification modules. |
| [Source.sha256](Source.sha256) | SHA-256 for 2,014 proof modules and 27 focused Lean checks. |
| [Build record](Build.md) | Integrated check and the earlier standalone build, with separate scopes. |

The historical classes of the indexed entries are 615 named, 11 dependency traces, two aggregate and one source. The 218 distinct visible Lean file and line references in the manuscript snapshot have corresponding indexed entries. The historical classification is retained independently of the new checks. The upstream revision fields refer to prior evidence and are not inputs to a build.

## What the commands check

1. `lake build` elaborates the library, the [paper entry points](../Paper) and the additional proof directories. The [Lake configuration](../lakefile.toml) disables automatic implicit parameters throughout the package. It treats warnings as errors for Pseudonym, DeviceBinding, Paper, Attribution, Holders, Verify, Verification and the audit executable.
2. `lake exe audit inventory` checks source module membership, the declaration index, reference types and direct proof terms, 20 matrix routes, 527 control names and 285 additional names. [Inventory](../Audit/Inventory.lean) uses `Lean.collectAxioms` on every declaration from the base and extension modules, the paper layer and the verification root, including internal names. Any dependency outside `propext`, `Classical.choice` and `Quot.sound` fails the audit, including `sorryAx`. Producer tooling and test scripts are outside the mathematical declaration count.
3. `lake exe audit dependencies` runs the seven original scripts, eight Option C scripts and four later checks in separate Lean processes with strict implicit and warning settings. The command checks each exit status, completion marker and exact multiset of required and excluded names. There are 1,550 required and 971 excluded occurrences.
4. `lake exe audit named` checks the other eight scripts and compares the reported names with the list for each file. The programmatic axiom check in the inventory covers these declarations as members of the complete library.
5. `lake exe audit` runs all three parts. The separate file integrity check is `sha256sum --check --quiet Evidence/Source.sha256` or `shasum -a 256 -c Evidence/Source.sha256`.

## Focused checks

| Test in [Audit/Frozen](../Audit/Frozen) | Question |
|---|---|
| [Family](../Audit/Frozen/CheckFamilyDependencies.lean) | Do the three recoveries invoke the same predicate theorem and their respective authentication arguments? |
| [Direct PS](../Audit/Frozen/CheckPSDateDependencies.lean) | Is direct PS recovery distinguished from deliberate privacy transfer? Which shared algebra and encodings appear? |
| [Held histories](../Audit/Frozen/CheckHeldDependencies.lean) | Do the two PS history bounds use earlier BBS privacy and the transfer argument while excluding twelve direct PS shortcuts? |
| [One show](../Audit/Frozen/CheckPSShowGate.lean) | Which inputs are available to the comparison and its public client? |
| [PS attribution](../Audit/Frozen/CheckPSAfterShows.lean) | Are the earlier honest presentations, entitlement rule and derived client carried through? |
| [BBS and keyed comparisons](../Audit/Frozen/CheckEntitledFamilies.lean) | Which family, issuer and public program dependencies remain? |
| [One pass](../Audit/Frozen/CheckSharpOnePass.lean) | Is the keyed comparison tied to the revised reporter and independent of the earlier retry procedure in the tested roots? |

The [Option C tests](../Audit/OptionC) cover the interleaved service, public clients, selective disclosure and same-record recovery. Start with [the common family dependency check](../Audit/OptionC/CheckThreeMix.lean) and [the public reporter check](../Audit/OptionC/CheckMixReporters.lean). The stage files in that directory and the [20 December validation record](Validation.txt) describe earlier runs.

The four additional scripts check [sampled issuer attribution](../Audit/CheckAttribution.lean), [grouped holders](../Audit/CheckGrouped.lean), [verification and repeated reads](../Audit/CheckVerificationStep.lean) and [the combined keyed result](../Audit/CheckEager.lean).

These tests are deliberately scoped. No assertion about an arbitrary plugin, implementation, physical hash or higher-level prose follows from the absence of a particular declaration. The [matrix](../Paper/Reuse/Matrix.lean) is a checked reference index. The mathematical conclusions and hypotheses remain in the cited theorems. Neither the matrix classification nor the prose is a separate formal security theorem.
