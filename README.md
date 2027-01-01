# Paper A · Credential proof reuse

**One library, one default build.** This Lean project answers two questions. What must a credential core and a predicate suite establish to work together? Which arguments remain valid after changing the installation? The holder still produces a fresh presentation for each verifier nonce.

[Reviewer walkthrough](WALKTHROUGH.md) · [Scientific guide](Evidence/PaperA.md) · [R and D theorem links](Evidence/Guide.md) · [Claim map](Evidence/ClaimMap.tsv) · [Entry points](Evidence/EntryPoints.tsv) · [20 edit cases](Evidence/MatrixReview.tsv)

## What is checked

* Under independent setup, the proofs cover completeness, knowledge with recovered openings, attribution to one successful issuance, and statistical privacy. The retained suite can serve another qualifying core. Carrying over an earlier presentation guarantee requires additional evidence specific to the property.
* On existing slots an added predicate can use a qualified retained suite (Route A) or the earlier presentation reader (Route B). For attribution the second route uses the actual projected wallet, its state and its successful log.
* Under a **shared logical random oracle**, a general recovery argument preserves the earlier searches and charges the new missing partner and conflict events. The principal application is a [second signed date interval](CredProofs/Applied/Extension/TwoDates.lean). PS and randomized BBS each use their own earlier signed DATE theorem. A second application adds a polynomial pseudonym on overlapping slots.
* In a **separate independent-setup experiment**, a comparison on a date difference can benefit from the authenticated domain even when the standalone suite cannot meet its contract. This is a conditional result. The signed applications above do not instantiate it.
* A separate predicate argument applies to compatible evidence from PS, BBS and the typed keyed BBS# extension. The held-PS privacy proofs use a BBS comparison inside the proof. Neither result extends the concrete two-core Route B claim to a third core.

The results are conditional on the displayed admission, setup, matching, simulation and residual bounds. Primitive security, deployed hashes, encodings, multi-user attribution, adaptive holder corruption and wall-clock reductions are outside this release. See [the scope and inventory](Evidence/PaperA.md) and [the concrete experiment](Evidence/RouteB.md).

## Verify

Use Linux x86-64, Bash, GNU command-line tools, Git, Python 3.10+ and Elan. The tested toolchain is Lean 4.36.0. [Lake](lake-manifest.json) pins 13 external packages including VCVio and Mathlib. The first run needs public network access or an existing cache of the exact revisions. An optional `lake exe cache get` fetches available external build artifacts. No earlier proof checkout or paper files are required.

For complete verification run the following command at the project root.

```sh
./verify.sh full
```

For the shorter path run `./verify.sh quick`. It builds the same default library and checks the source inventory, package pins, layer boundaries, registrations, library axioms, baseline and study dependency inventories, negative controls and local citation anchors. It ends in `PAPER A quick PASS`. Full verification adds the sanity suite and finite checks, the transitive trust scan, individual kernel checks and two fresh replays. Expect `TRUST PASS`, `REPLAY COVERAGE PASS` and `PAPER A full PASS`. Any failing stage returns a nonzero exit code. Logs and tables go to `.lake/review/`.

Allow about 1–3 minutes for the first-party build and quick path with external packages cached, or about half a minute for a warm quick check. Budget roughly 8–20 minutes for the complete check on a recent multicore workstation with cached dependencies. External downloads and uncached dependency compilation can take substantially longer. Plan for about 32 GiB of RAM, a 64 MiB allowable stack and adequate space for the pinned Mathlib toolchain and cache. The default is six build threads and four individual replay workers. Reduce `LEAN_NUM_THREADS` and `REPLAY_JOBS` for smaller machines. The two fresh replays run concurrently. Package import advisories may be visible during the build.

**Checker diagnostic.** The extra bare-prefix command `leanchecker -v CredProofs` has crashed on this toolchain, also with a single worker. The same issue reproduced on some library-only pairs. The supported full procedure checks each submodule in a separate process and both exact roots with `--fresh`. [Diagnostic notes and coverage](Evidence/Diagnostics.md) retain the failures.

## Find a result

1. Start with [ClaimMap.tsv](Evidence/ClaimMap.tsv) for the claim, model, proof status, assumptions, remaining inference and IDs. The experimental distinctions are summarized in [PaperA.md](Evidence/PaperA.md).
2. Look up the IDs in [EntryPoints.tsv](Evidence/EntryPoints.tsv) or use the [clickable R and D guide](Evidence/Guide.md). [Migration.tsv](Evidence/Migration.tsv) maps the previous draft and both study editions.
3. Check [Roots.tsv](Evidence/Roots.tsv) and the [study dependency paths](Evidence/Studies/Paths.tsv). The build writes the type and body edges to `.lake/review/Scan.tsv`.

This scientific candidate is for independent review. The [input revisions](Evidence/Sources.tsv) remain separate. The manuscript's proof pin and numbering are unchanged.
