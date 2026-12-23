# Composing and reusing credential proofs

A standalone Lean 4 library for two questions. What must a credential core and its predicate family establish to work together? Which security arguments can be reused when either changes?

**Development edition · `d5a8d5af`.** Start here to read the proofs. The [draft guide](Guide/Paper.md) follows `3951da40`. The paper continues to cite `40fe5d30` through submission. The choice of a canonical edition remains open. Any freeze decision requires a build on a clean machine and a fresh kernel replay.

| I want to… | Start here | First command |
|---|---|---|
| Follow a paper claim | [Section guide](Guide/Paper.md) and [installation lemmas for all 20 cells](Guide/Reuse.md) | `python3 Guide/find.py --cell replaceCore privacy` |
| Develop a credential core or predicate | [Provider guide](ARCHITECTURE.md) and [choosing a policy](Spec/README.md) | `lake build +Spec` |
| Read the reusable arguments | [Generic proofs](Proofs.lean) and [concrete bridges](Bridges.lean) | `lake build +Proofs` |
| Compare an implementation with Lean | [Test vectors and JSON input](Vectors/README.md) | `lake build +Applications.Vectors.Selection` |
| Review the evidence | [Review checklist](Guide/Review.md) and [audit guide](Evidence/Composition/README.md) | `bash Audit/Composition/Edition.sh` |

## How to read one proof

Start with [the independent-setup endpoint](Bridges/Composition/Endpoints.lean). It uses the [common composition argument](Proofs/Composition/Readers.lean) after checking the [installed clients](Bridges/Composition/Clients.lean). For a change to that system see the [four edit endpoints](Bridges/Reuse/Endpoints.lean). For completeness or privacy alone under core replacement use [the two separate statements](Bridges/Reuse/Core.lean).

The [original references](Paper) have the same types as their source theorems and point to them directly. The development derivations combine generic bound calculations with installation lemmas from the original library and the bridges. The [cell guide](Guide/Reuse.md) names the decisive steps. The [route audit](Audit/Composition/Routes.lean) checks how those derivations reach the earlier statements.

## Shared-oracle applications

The [original build root](Verification.lean) includes the [interleaved issuance applications](Audit/OptionC/GATE3.md) for PS, BBS and typed keyed BBS#, plus three later proof directories. The [draft guide](Guide/Paper.md) locates the relevant results in Sections V and VII.

| Directory | Where to start |
|---|---|
| [Attribution](Attribution) | Sampled issuer keys for [BBS](Attribution/BbsSampled.lean) and [keyed BBS#](Attribution/KeyedSixSampled.lean) |
| [Holders](Holders) | [Atomic disclosure](Holders/Atomic.lean) of credentials sharing a registered holder key and [sampled-key attribution](Holders/Six.lean) |
| [Verify](Verify) | [Pre-challenge verification](Verify/Interface.lean) on the persistent oracle table, [combined attribution](Verify/Six.lean) and a [two-credential example](Verify/Example.lean) |

The combined keyed theorem charges the provider for a client with access to both signing and verification. The signing-only result uses a different client.

## Check the artifact

Use Git, a working Lean toolchain manager (elan), a native toolchain for Lake, Bash and Python 3.10 or later. Run the following from the repository root in an environment without a custom `LEAN_PATH`.

```sh
bash Audit/Composition/Edition.sh
```

The [driver](Audit/Composition/Edition.sh) runs the default build, original audit, architecture and composition checks and both vector suites. Use `--fresh` to append kernel replay. The full audit checks clean, pinned Git dependency checkouts. For a smaller build choose a path above.

Lean 4.36.0 and the external packages are pinned by [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). An initial build needs network access or the pinned dependency cache. A prepopulated `.lake/packages` can be used if the checkout revisions and toolchain agree with the manifest. Leave `.lake/build` empty for a first-party build from source. Updating dependency pins changes this check.

| To inspect | Command | Original proof modules excluding paper wrappers |
|---|---|---:|
| The general argument, models and matrix | `lake build +Paper.Theory` | 402 |
| The manuscript index and principal applications | `lake build +Paper.Core` | 1,739 |
| Earlier paper and original audit dependencies | `lake build +Paper` | 1,879 |
| Original library with its 35 extensions | `lake build +Verification` | 2,014 |

The new directories add 73 modules on top of the original project. After the full build, `lake exe audit inventory` checks the 1,979 base modules and 35 extensions, the declaration index, references, matrix and axiom dependencies. `lake exe audit dependencies` runs 19 scoped dependency and interface tests. `lake exe audit named` matches eight scripts against 285 recorded Option C names. The default audit runs all three modes. Failure of any check gives a nonzero exit status.

For a short reading exercise, import `Paper.Theory` in the Lean editor and inspect the following declarations.

```lean
import Paper.Theory

#check Paper.Contracts.sameFamilyGame
#check Paper.Composition.selectedMembers
#check Paper.Reuse.Core.fourGuarantees
#print Paper.Reuse.Matrix.reference
```

## What carries over

A qualifying predicate family can be reused within its public input and program domain. Each credential provider supplies its own authentication argument. Each composition must connect the same signed values, openings and projected programs. Earlier *whole-presentation* bounds can sometimes be reused for honest inputs under additional coverage hypotheses.

The independent-setup table concerns a single fresh presentation. The [shared-oracle examples](Paper/Applications) have their own experiments. In particular, the BBS, PS and typed keyed BBS# applications share a predicate-reader argument. Their replay procedures, issuer conditions and numerical allowances differ.

## Evidence and scope

- [Current guide](Guide/Paper.md) follows the supplied draft. [Paper map](PAPER-MAP.md) preserves the historical outline.
- [Evidence guide](Evidence/README.md) describes the source snapshot, checks, prior evidence and limits of the audit.
- [Declaration index](Evidence/Claims.tsv) and [entry points](Evidence/EntryPoints.tsv) identify exact files and lines. [Source digests](Evidence/Source.sha256) cover the copied Lean sources.
- [Review preparation](Review/README.md) covers an earlier edition. Its export list does not cover this development tree.

The original notices and third-party licenses are preserved. This identified development tree is not an anonymous submission. The scope is conditional proofs in the indicated models and functional checks of selected logical operations. Physical hashes, full byte interoperability, ACL2 correspondence and general running-time guarantees remain outside these claims.

See [LICENSE](LICENSE), [NOTICE](NOTICE) and the [retained package notices](Licenses).
