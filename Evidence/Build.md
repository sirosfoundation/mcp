# A1 producer build

**20 December 2026 UTC · Linux x86-64 · Lean 4.36.0**

[Validation output and input digests](Validation.txt) · [Library import edges](Imports.tsv) · [Upstream source digests](Source.sha256)

This is the producing team's check with cached dependencies. No claim of independent third-party reproduction or of compiling all external libraries from source is made.

## Procedure

1. Select the manuscript declarations, supplementary witnesses and focused checks. Follow the first-party import graph. Copy 1,879 Lean modules and seven test scripts byte for byte from the pinned source. Keep all six original namespaces. Check source hashes, the toolchain and the 13 Git revisions in the dependency lock.
2. Start in a separate workspace with no first-party build outputs. Use a private copy of the third-party package cache, with matching Git revisions and clean tracked sources. Clear custom Lean paths. Confirm that every search path resolves within the new workspace or the pinned toolchain.
3. Build the common library once with `lake build +Paper.Library`. Record the SHA-256 of every first-party library object. The initial library build took about 6 minutes 15 seconds with 12 worker threads and a 44 GiB cap. This timing excludes external downloads.
4. Work on the theory, applications and audit in separate capped sessions. Run `lake build +Paper.Theory` and `lake build +Paper.Applications`, then integrate with `lake build`. Retain the completed checks under one command, `lake exe audit`. The final audit took about 45 seconds. Recheck all 1,879 object digests.
5. Separately compare the library with the producer's historical compiled environments. This historical comparison is outside the build and audit paths. It needs the archived compiled inputs. The optional [comparator](../Review/Compare.lean) reads two text files containing the old and new Lean search paths, then loads each set of library roots. It checks declaration kind, home module, universes, expression types, safety, partiality and available expression bodies. Neither path file is distributed.

## Results

| Check | Result |
|---|---|
| Original sources | 1,886 digests matched |
| First-party library | 1,879 modules and 48,325 declarations |
| Paper layer | 22 modules and 163 declarations |
| Allowed axioms | 48,488 declarations checked including 22,135 internal names. Only `propext`, `Classical.choice` and `Quot.sound` permitted |
| Historical library comparison | Zero missing or changed declarations. All 48,325 types and 46,635 available expression values matched. The remaining 1,690 declarations have no such expression value |
| Provenance | 629 index entries and 23 supplemental theorem locations resolved in the expected modules |
| Entry references | All 59 types and direct theorem references checked |
| Reuse index | 20 distinct change and property pairs checked |
| Focused dependencies | Seven scripts passed. 419 required and 238 excluded occurrences. All 260 distinct control names resolved |
| Shared library | All 1,879 object digests unchanged after integration |
| Anonymous review | Held for notice and attribution review. See [review preparation](../Review/README.md) |

The frozen library emitted module-system migration notices and three unused-section-variable warnings under its original settings. The audit executable linked without optional native VCVio cryptographic backends. These proofs use the mathematical definitions. No claim about those backends is made. Neither the prepopulated build nor the historical comparison certifies external binaries or manuscript wording.
