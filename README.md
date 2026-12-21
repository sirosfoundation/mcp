# Composing and reusing credential proofs

A standalone Lean 4 artifact for two questions. Under what conditions can a credential proof and independently developed predicates be composed securely? Which arguments survive a change to that composition?

**Start with [the composition theorem](Paper/Composition.lean) and [the reuse table](PAPER-MAP.md#reuse-for-one-fresh-presentation).** The entries under [Paper](Paper) are checked references. Each has the same type as its source theorem, with a direct proof term pointing to the original. The full hypotheses are available in [Lib](Lib) and in Lean by hovering over the reference.

The [default build](Verification.lean) includes the [interleaved issuance applications](Audit/OptionC/GATE3.md) for PS, BBS and typed keyed BBS#, plus three later proof directories. The paper entry points and paper map keep their earlier scope.

| Directory | Where to start |
|---|---|
| [Attribution](Attribution) | Sampled issuer keys for [BBS](Attribution/BbsSampled.lean) and [keyed BBS#](Attribution/KeyedSixSampled.lean) |
| [Holders](Holders) | [Atomic disclosure](Holders/Atomic.lean) of credentials sharing a registered holder key and [sampled-key attribution](Holders/Six.lean) |
| [Verify](Verify) | [Pre-challenge verification](Verify/Interface.lean) on the persistent oracle table, [combined attribution](Verify/Six.lean) and a [two-credential example](Verify/Example.lean) |

The combined keyed theorem charges the provider for a client with access to both signing and verification. The signing-only result uses a different client.

## Check the artifact

Use Git, a working Lean toolchain manager (elan) and a native toolchain for Lake. Run the following from the repository root in an environment without a custom `LEAN_PATH`.

```sh
lake build
lake exe audit
```

Lean 4.36.0 and the external packages are pinned by [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). An initial build needs network access or the pinned dependency cache. A prepopulated `.lake/packages` can be used if the checkout revisions and toolchain agree with the manifest. Leave `.lake/build` empty for a first-party build from source. Updating dependency pins changes this check.

| To inspect | Command | Proof modules excluding paper wrappers |
|---|---|---:|
| The general argument, models and matrix | `lake build +Paper.Theory` | 402 |
| The manuscript index and principal applications | `lake build +Paper.Core` | 1,739 |
| Earlier paper and original audit dependencies | `lake build +Paper` | 1,879 |
| Complete library and all extensions | `lake build` | 2,014 |

After the full build, `lake exe audit inventory` checks the 1,979 base modules and 35 extensions, the declaration index, references, matrix and axiom dependencies. `lake exe audit dependencies` runs 19 scoped dependency and interface tests. `lake exe audit named` matches eight scripts against 285 recorded Option C names. The default audit runs all three modes. Failure of any check gives a nonzero exit status.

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

- [Paper map](PAPER-MAP.md) links the questions to the relevant statements, costs and limits.
- [Evidence guide](Evidence/README.md) describes the source snapshot, checks, prior evidence and limits of the audit.
- [Declaration index](Evidence/Claims.tsv) and [entry points](Evidence/EntryPoints.tsv) identify exact files and lines. [Source digests](Evidence/Source.sha256) cover the copied Lean sources.
- [Review preparation](Review/README.md) explains how to create a separate review tree and compare its compiled contents with the identified edition.

This branch is the **identified, standalone Lean edition**. It preserves the mathematical sources of [MCP 20fd9425](https://github.com/sirosfoundation/mcp/commit/20fd94251ffa9ac9361bc273da7a7e28d602b9f1). The extension comes from [Option C 4965dc1b](https://github.com/sirosfoundation/mcp/commit/4965dc1bc22de8162daad35fabd3540abf41288d). The paper citation remains unchanged. The two ACL2 verifier results `four-record-iff` and `four-flat-public-evidence`, byte-fixture checks and any cross-prover correspondence are outside this edition. The examples establish conditional statements in their stated models. They do not prove physical-hash security, wire compatibility of the three cores, or total polynomial running time.

See [LICENSE](LICENSE), [NOTICE](NOTICE) and the [retained package notices](Licenses).
