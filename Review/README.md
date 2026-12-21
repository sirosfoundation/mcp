# Preparing a separate review copy

The identified repository keeps the original licenses, copyright headers, modification notices and evidence. Use the resulting source archive alone for review. Keep identified manifests, producer logs, comparison paths and Git history separate.

## Generate the source tree

From a clean checkout of this identified edition, use the pinned toolchain and GNU `sha256sum` on Linux. Choose a new directory outside the checkout.

```sh
sha256sum --check --quiet Evidence/Source.sha256
lean --run Review/Prepare.lean ../credential-proofs
```

[Prepare](Prepare.lean) copies only the [listed inputs](Inputs.txt). It refuses to overwrite a directory, rejects unexpected headers and checks every output path and body for the configured markers. A failed command leaves a partial directory unsuitable for use. Always choose a fresh target.

* The copy has 2,091 files. It includes the three additional proof directories and their four checks, the locked dependencies' specifications, the evidence tables, the guide and the notices. It excludes Git data, binaries, caches, producer tools, host receipts and identified provenance.
* Only the authorized first-party attribution changes on 2,040 source and test headers, the modification credit in the adapted file and five notice documents. The adapted source retains the original author, copyright, license and description of changes. Each Lean edit preserves line numbers and byte offsets. Lean may retain source positions in generated proof terms, so the anonymous attribution must occupy exactly the same number of bytes. The Apache license is identical.
* The tool regenerates the source checksum list and the corresponding digests in the claim index. It masks upstream paths, external source references and prior revision IDs. The reviewer guide becomes `README.md`.

## Verify the distribution

Archive only regular files in sorted order under `credential-proofs/`, with neutral owner, group, permissions and timestamps. Exclude extended attributes and the original archive filename from gzip metadata. Compare two independent exports. Inspect the unpacked members and the actual URLs and notices in addition to the automated marker checks. Public sources may still be recognizable by their content.

Build the identified checkout and a fresh extraction separately. From each root run `lake build` and `lake exe audit` with no custom Lean paths and no prior first-party build outputs. Save the two results of `lake env printenv LEAN_PATH` privately, one line per file. From the identified checkout run the comparison using absolute paths to those two files.

```sh
lean --run Review/Compare.lean full /path/to/identified-path.txt /path/to/review-path.txt
```

[Compare](Compare.lean) checks module membership, names in both directions, declaration kinds and origins, universes, expression types, safety, partiality and all available expression bodies. Full mode loads `Verification` and `RunAudit` in each environment. Library mode compares the first-party library with the archived verified inputs and requires the separate historical search path. The earlier compiled environments are unnecessary for a reviewer running the default audit.

The comparison cannot prove anonymity or equivalence of all native executables. The release checks concern the extracted files and their Lean declarations. Each later change to an included file requires an updated review receipt.
