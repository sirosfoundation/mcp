# Composing and reusing credential proofs

## Run the checks

Use Lean 4.36.0 through elan, Git, Lake and a native build toolchain on Linux. Start in the extracted directory with no custom Lean search paths. The 13 pinned dependencies in `lake-manifest.json` require network access or a matching third-party package cache. The archive contains source and evidence only.

```sh
sha256sum --check --quiet Evidence/Source.sha256
lake build
lake exe audit
```

The first command checks 1,979 base modules, 35 additional modules and 27 focused tests in this copy. The build imports the entire library through [Verification](Verification.lean). The audit checks internal declarations as well as named theorems, matches the evidence tables, and runs all 27 tests in separate Lean processes. A failed check gives a nonzero exit status. The three audit modes are `inventory`, `dependencies` and `named`. Omitting the mode runs all three.

## Follow the argument

| Question | Entry point |
| --- | --- |
| What does a predicate family guarantee? | [Contracts](Paper/Contracts.lean) |
| What must the installation supply? | [Composition](Paper/Composition.lean) |
| Which arguments survive a change? | [Reuse matrix](Paper/Reuse/Matrix.lean) and [20 checked routes](Evidence/Matrix.tsv) |
| How do the three authentication methods use the family? | [Three cores](Paper/Applications/ThreeCores.lean) |
| How do prior calls and holder disclosures affect attribution? | [Interleaved service](Audit/OptionC/README.md) and [three bounds](Audit/OptionC/GATE3.md) |
| Where are the additional issuer and holder guarantees? | [Sampled issuers](Attribution), [multi-credential holders](Holders/Six.lean) and [verification before the final challenge](Verify/Six.lean) |

The independent-setup matrix concerns one fresh presentation. The three shared logical oracle applications have their own issuer, replay and observation conditions. The extension adds a bounded interaction before one final challenge. The security statements are conditional on the explicit hypotheses in their types. The artifact does not establish wire interoperability, deployed hash behavior or total runtime.

[Claims](Evidence/Claims.tsv) and [theorem references](Evidence/EntryPoints.tsv) identify the source declarations. [Dependencies](Evidence/Controls.tsv) records the positive and negative checks. [Additional names](Evidence/OptionC.tsv) lists all 285 focused extension queries. The local filenames and content digests refer to this review copy. External provenance fields have been withheld for review.

First-party attribution is anonymized for review. Third-party credits and modification descriptions appear in the sources, [license](LICENSE), [notice](NOTICE) and [component notices](Licenses).
