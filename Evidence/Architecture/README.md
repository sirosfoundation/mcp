# Reading and reproducing the architecture evidence

[Architecture](../../ARCHITECTURE.md) · [Assumptions](Assumptions.md) · [Boundaries](Boundaries.md) · [Twenty entries](Operations.tsv)

See [the current composition checks](../Composition/README.md) for the eight additional endpoint checks, import closures, draft links and implementation examples. This directory records the additive separation. It covers the independent-setup interfaces and the native family reader on compatible evidence. The original implementation, proofs and reference declarations remain in their original modules.

## Independent import

The [module list](SpecModules.txt) contains 16 specification modules. [All 841 declarations](SpecDeclarations.tsv) have a recorded home, declaration kind and reason. Of the [113 listed theorem entries](SpecLemmas.tsv), 108 are Lean-generated constructor injectivity or size facts. Four are projections of well-formedness evidence supplied with a request. The last is a generated nonzero-length proof for the credential slot. None proves a provider's security claim.

[Isolate.sh](../../Audit/Architecture/Isolate.sh) prepares a temporary directory with only specification objects, pinned libraries and Lean on its search path. It runs the preservation checker's [isolation test](../../Audit/Architecture/Isolation.lean) unchanged. It checks direct imports, inventories, axioms and declaration references including bodies. The [denial list](ForbiddenTargets.tsv) contains the original 802 indexed targets and every added declaration outside the specification. It then runs two consumer examples in this environment. A direct import and an indirect reference to a forbidden certificate would both fail the test.

## Original statements

The [strict correspondence check](../../Audit/Architecture/Exact.lean) compares universe parameters and literal expression trees. It also walks the proof body and its dependencies. The original theorem being reproduced is forbidden as a dependency of the new result. The application-specific supporting arguments and other existing lemmas are deliberately reused.

| Original endpoint | Corresponding checked derivation | Scope |
|---|---|---|
| `Selection.assemble` | `Bridges.Composition.assemble` | Selected occurrences and early issuance |
| `Exchange.reuseFamily` | `Bridges.CoreChange.replacement` | Honest coverage and separate public and issuer closures |
| `Increment.addOne` | `Bridges.Edits.add` | Added proof over existing slots |
| `Increment.replaceOne` | `Bridges.Edits.replace` | Covered edit with retained certificate |
| `Increment.removeOne` | `Bridges.Edits.remove` | Covered honest projection plus retained knowledge |
| `Exchange.Family.substitute` | `Bridges.Replacement.replacement` | Recovery for one eligible submitted program |
| `Exchange.Family.substituteIssued` | `Bridges.CoreChange.issued` | Recovery for the issued program |
| `BbsDatePm.Config.qualifiedRecovery` | `Bridges.Applications.bbs` | Installed BBS core and two native readers |
| `PSDatePm.Config.qualifiedRecovery` | `Bridges.Applications.ps` | Installed PS core and two native readers |
| `SharpVec.WithPm.qualifiedRecovery` | `Bridges.Applications.sharp` | Keyed verification, two credential challenges and one holder/vector row |

For the first seven, [OriginalTypes](../../Bridges/StatementCorrespondence/OriginalTypes.lean) specializes the new interfaces in the exact former vocabulary. The [matrix checker](../../Audit/Architecture/Compare.py) joins the first five to each of the 20 registered property entries, preserving the route, allowance and conditions. Generic result propositions describe obligations on data. The bridges supply the proof for the actual installation. The public and issuer proofs can use different projections.

For the last three, ordinary source re-elaboration generates different internal binder names and fresh `match_1` and `match_5` helpers for the two query tests. The standalone `recoveryFromSpec` propositions are definitionally equal to the old propositions. They do not have literally identical syntax trees. The [three application adapters](../../Bridges/ApplicationCorrespondence/OriginalTypes.lean) ask Lean for the original **type** and supply each independently derived proof as the body. Kernel checking establishes that conversion. The strict comparison is against these exported endpoints. It never equates the two generated helper names or relaxes equality on an original declaration.

## Reproducibility

The original `lake exe audit` remains separate. It checks all 59 original reference declarations, the original matrix and the existing dependency and named tests. The [architecture audit](../../Audit/Architecture/Check.sh) adds isolation, the independent provider exercises, the strict endpoints, negative dependency checks and the [new declaration inventory](Additions.tsv). The [replay command](../../Audit/Architecture/Replay.sh) compiles an aggregate import, checks that it includes the [listed modules](Modules.txt), then runs the pinned kernel checker with `--fresh`.

The external preservation comparison uses [ordered roots](Roots.txt), [all modules](Modules.txt) and a [separate inventory for these additions](Extension.tsv). The original control inputs and the approved tool remain unchanged. The additional list is an input for this edition only. No moves or renames are requested. For the proof-level argument, keep the old and new object directories separate and use the exact baseline root order.

The original identified sources and their license notices are preserved. The historical review export lists refer to the earlier edition. This package is a development tree and carries no submission or anonymization approval.

## Earlier measurements for the separated predecessor

These measurements describe the first 45 added modules. For this development edition see [the current counts](../Composition/README.md#scope-of-the-counts). The earlier cold-build timings do not measure the extended tree.

| Check | Result |
|---|---|
| Clean default build, first-party outputs absent | 369.835 s for 11,197 Lake jobs, including the 45 new modules. The 13 pinned external packages were cached. |
| Memory | The cold build session used a 40 GiB cap, 18 threads and a 16.32 GiB cgroup peak including file cache. |
| Rebuild after a proof-only change | 8.158 s, 14 modules, no specification module rebuilt. |
| Rebuild after a specification change | 11.363 s, 34 modules. Neither edit rebuilt an original module. |
| No change, warm | 0.950 s before and after the edit tests, zero modules. |
| Strict comparison | 53,316 visible declarations and 53,583 stored copies, including 267 shadowed copies. No moves, renames or differences. |
| Added inventory | 1,146 declarations in 45 modules. The 34 additional instances are generated structural size instances for new types. All 520 original instance registrations match. |
| Isolation | 748 declarations in 13 modules. 19,935 dependency names traversed, zero violations. |
| Original audit | All 59 references, 20 matrix cells, 19 dependency and interface tests and 285 named extension checks passed. |
| Architecture audit | All 10 literal types, required dependency paths and 20 matrix comparisons passed. |

The timing experiment used a disposable copy with eight threads. It inserted the identity function into the body of `Proofs.recover`, restored it, and then did the same to the eligibility condition in `Spec.Game.Knowledge`. Each edit changed the compiled object. Each restoration recovered the previous object digest. The measurements describe those two edits only. The build reported 118 module-system warnings and three unused-variable warnings in the unchanged library, with none in the additions.

The final specification uses a noncomputable natural-number recursor for independent sampling. A first recursive formulation emitted an executable helper rejected by the safety check. The replacement is proved equal to the original sampling algorithm in [samples_eq](../../Bridges/ExistingDefinitions/Joint.lean). Neither the rejected helper nor a new trust exception is part of the artifact.
