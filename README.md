# Paper A · Credential proof reuse

**One library, one default build.** This Lean project answers two questions. What must a credential core and a predicate suite establish to work together? Which arguments remain valid after changing the installation? The holder still produces a fresh presentation for each verifier nonce.

[Reviewer walkthrough](WALKTHROUGH.md) · [18 numbered results](Evidence/Headlines.tsv) · [Claim review](Evidence/Correspondence.tsv) · [Statements and proofs](Evidence/Results.tsv) · [20 edit cases](Evidence/MatrixReview.tsv)

## What is checked

* Under independent setup, the proofs cover completeness, knowledge with recovered openings, attribution to one successful issuance, and statistical privacy. The retained suite can serve another qualifying core. Carrying over an earlier presentation guarantee requires additional evidence specific to the property.
* On existing slots an added predicate can use a qualified retained suite (Route A) or the earlier presentation reader (Route B). For attribution the second route uses the actual projected wallet, its state and its successful log.
* In a persistent **logical** random oracle, PS and randomized BBS each reuse their own signed DATE proof when adding a polynomial pseudonym on overlapping slots. The common projection preserves the earlier searches. The proof charges the new missing partner and disagreement events. It establishes no general improvement in the numerical bound.
* A separate predicate argument applies to compatible evidence from PS, BBS and the typed keyed BBS# extension. The held-PS privacy proofs use a BBS comparison inside the proof. Neither result extends the concrete two-core Route B claim to a third core.

The results are conditional on the displayed admission, setup, matching, simulation and residual bounds. Primitive security, deployed hashes, encodings, multi-user attribution, adaptive holder corruption and wall-clock reductions are outside this release. See [the scope and inventory](Evidence/PaperA.md) and [the concrete experiment](Evidence/RouteB.md).

## Verify

Use Linux x86-64, Bash, GNU command-line tools, Git, Python 3.10+ and Elan. The tested toolchain is Lean 4.36.0. [Lake](lake-manifest.json) pins 13 external packages including VCVio and Mathlib. The first run needs public network access or an existing cache of the exact revisions. An optional `lake exe cache get` fetches available external build artifacts. No earlier proof checkout or paper files are required.

For complete verification run the following command at the project root.

```sh
./verify.sh full
```

For the shorter path run `./verify.sh quick`. It builds the same default library and checks the source inventory, package pins, layer boundaries, registrations, library axioms, both dependency inventories, negative controls and local citation anchors. It ends in `PAPER A quick PASS`. Full verification adds the sanity suite and finite checks, the transitive trust scan, individual kernel checks and two fresh replays. Expect `TRUST PASS`, `REPLAY COVERAGE PASS` and `PAPER A full PASS`. Any failing stage returns a nonzero exit code. Logs and tables go to `.lake/review/`.

Allow about 1–3 minutes for the first-party build and quick path with external packages cached, or about half a minute for a warm quick check. Budget roughly 8–20 minutes for the complete check on a recent multicore workstation with cached dependencies. External downloads and uncached dependency compilation can take substantially longer. Plan for about 32 GiB of RAM, a 64 MiB allowable stack and adequate space for the pinned Mathlib toolchain and cache. The default is six build threads and four individual replay workers. Reduce `LEAN_NUM_THREADS` and `REPLAY_JOBS` for smaller machines. The two fresh replays run concurrently. Package import advisories may be visible during the build.

**Checker diagnostic.** The extra bare-prefix command `leanchecker -v CredProofs` has crashed on this toolchain, also with a single worker. The same issue reproduced on some library-only pairs. The supported full procedure checks each submodule in a separate process and both exact roots with `--fresh`. [Diagnostic notes and coverage](Evidence/Diagnostics.md) retain the failures.

## Find a result

1. Look up the LaTeX label in [Correspondence.tsv](Evidence/Correspondence.tsv). The mechanization column and the assumptions column answer different questions.
2. Follow its evidence IDs in [Results.tsv](Evidence/Results.tsv) to the statement, implementing declaration and registration where present. [PaperLinks.tsv](Evidence/PaperLinks.tsv) preserves the actual draft links, including [citation issues](Evidence/LinkReview.tsv).
3. Inspect the declaration in [Roots.tsv](Evidence/Roots.tsv). The generated `.lake/review/Scan.tsv` contains the direct type and body edges. [Source inventories and conventions](Evidence/PaperA.md) explain the counts.

The [revision map](Evidence/PaperA.md#source-revisions) records the source editions and reviewed draft. This is a scientific review candidate. The original source editions and the manuscript are unchanged.
