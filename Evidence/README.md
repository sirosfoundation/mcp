# Evidence and reproducibility

## Snapshot

The mathematical sources are from [MCP 20fd9425](https://github.com/sirosfoundation/mcp/tree/20fd94251ffa9ac9361bc273da7a7e28d602b9f1/etsi-ts-1194762/lean). The navigation index corresponds to manuscript snapshot `a2f52645636ef8c394b4b9905e137416c7162019`. Source links in this repository are relative to its root. The identified artifact is separate from the manuscript and the earlier MCP history.

| File | Meaning |
|---|---|
| [Claims.tsv](Claims.tsv) | 629 distinct manuscript declarations with their historical classifications, followed by 23 supplemental theorem locations from 18 Appendix E modules. IDs beginning with I are indexed entries. E identifies a supplemental location. |
| [EntryPoints.tsv](EntryPoints.tsv) | 59 paper-facing references, exact source names and links to the claim IDs. |
| [Topics.tsv](Topics.tsv) | Reading order and number of checked references for each topic. |
| [Matrix.tsv](Matrix.tsv) | One row per change and property. The Lean index checks all 20 reference and route assignments. Cost mnemonics and short conditions are explained in the [paper map](../PAPER-MAP.md). |
| [Controls.tsv](Controls.tsv) | Each dependency script, direction, declaration and occurrence count. A declaration can be required by one route and excluded from another. Inspect the script for the corresponding roots. |
| [Modules.txt](Modules.txt) | Complete first-party library set. [TheoryModules.txt](TheoryModules.txt) and [IndexedModules.txt](IndexedModules.txt) give the smaller import closures. |
| [Source.sha256](Source.sha256) | SHA-256 for the 1,879 original library files and seven original Lean checks. |
| [Build record](Build.md) | Producer run, methods and scope. No machine paths or raw logs are needed to check the artifact. |

The historical classes of the indexed entries are 615 named, 11 dependency traces, two aggregate and one source. The 218 distinct visible Lean file and line references in the manuscript snapshot have corresponding indexed entries. The historical classification is retained independently of the new checks. The upstream revision fields refer to prior evidence and are not inputs to a build.

## What the commands check

1. `lake build` elaborates the library and the [paper entry points](../Paper). The [Lake configuration](../lakefile.toml) disables automatic implicit parameters throughout the package. It also treats warnings as errors for Pseudonym, DeviceBinding, Paper and the audit executable. Module identities are preserved across the six source roots.
2. `lake exe audit dependencies` runs the seven original scripts in isolated Lean processes with strict implicit and warning settings. It checks each script's exit status, completion marker and the exact multiset of required and excluded names in [Controls.tsv](Controls.tsv). Its reachability tests traverse declared dependencies. A file import alone is not evidence that a specific authentication argument was used.
3. `lake exe audit inventory` imports the complete paper artifact. It resolves every indexed declaration in its recorded module and every control name. It checks the referenced theorem's universe parameters, type and direct use of the original constant, and compares the matrix with the checked Lean index. It then uses `Lean.collectAxioms` on every imported declaration of the six retained roots and `Paper`, including internal names. Any dependency outside `propext`, `Classical.choice` and `Quot.sound` fails the audit. This also rejects `sorryAx`. Validation utilities are outside the mathematical declaration count.
4. `lake exe audit` runs both parts. From the repository root, an optional file integrity check is `sha256sum -c Evidence/Source.sha256` or `shasum -a 256 -c Evidence/Source.sha256`. File integrity, dependency reachability and proof checking answer different questions.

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

These tests are deliberately scoped. No assertion about an arbitrary plugin, implementation, physical hash or higher-level prose follows from the absence of a particular declaration. The [matrix](../Paper/Reuse/Matrix.lean) is a checked reference index. The mathematical conclusions and hypotheses remain in the cited theorems. Neither the matrix classification nor the prose is a separate formal security theorem.
