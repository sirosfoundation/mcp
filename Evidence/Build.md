# Default build with the attribution and holder extensions

On 21 December 2026, `lake build` compiled the 35 modules from [the checked extension revision](https://github.com/sirosfoundation/mcp/tree/3ddf8318a4fcbfe00ee5e48b8600d9da179a5214) and the updated [Verification](../Verification.lean) entry point. The build used an isolated copy of the earlier library and paper cache. All 1,979 base library object hashes matched before and after the build. No extension outputs or previous verification root were present at the start. All 13 third-party revisions matched the manifest.

The incremental build took 31.3 seconds on Linux x86-64 with Lean 4.36.0, ten worker threads and a 40 GiB cap. The full `lake exe audit` took 2 minutes 2.5 seconds under the same cap.

| Check | Result |
|---|---|
| Loaded modules | 1,979 under `Lib/`, 35 extensions and 22 paper modules, plus the verification root |
| Axiom inventory | 53,301 declarations passed, including 25,107 internal names. Only `propext`, `Classical.choice` and `Quot.sound` were allowed. |
| Dependency and interface checks | 19 scripts matched 1,550 required and 971 excluded occurrences across 527 names. |
| Named checks | Eight scripts matched 285 names. |
| Review preparation | Staged 2,091 files and checked 2,041 source digests. Lean files differed only by the approved attribution substitutions. |

This run tested the identified build and review staging. A new review archive still needs its own build and compiled comparison before release.

# Earlier standalone verification on 20 December 2026

The [validation record](Validation.txt) and remaining sections describe the earlier [standalone revision](https://github.com/sirosfoundation/mcp/tree/9eb5176600f9ff08523578ba9db107acdc37f48b). Its archive digest and comparison apply to that revision alone. The [evidence guide](README.md) describes the current checks.

## Builds from first-party source

The identified build and a separate extraction of the review archive both started without any first-party Lean objects or build directories. Each used its own copy of the third-party cache. All 13 dependency checkouts matched the locked revisions and had clean tracked sources. All 15 Lean search paths resolved within the respective work area or the pinned toolchain. Neither build required access to an earlier first-party checkout.

| Linux x86-64, Lean 4.36.0 | Default build | Full audit |
|---|---:|---:|
| Identified | 6m26.307s | 1m19.878s |
| Extracted review source | 6m29.159s | 1m19.335s |

Builds used 12 Lean worker threads and a 44 GiB cap. Audits used six threads and a 26 GiB cap. The timings exclude downloads and dependency preparation. Both builds reported the same upstream module-system warnings and three unused section-variable warnings. The original source and warning policy were retained. VCVio reported that optional native backends for hashing, ML-KEM, ML-DSA and Falcon were disabled. This audit checks Lean declarations. It does not exercise those native implementations.

## Results

| Check | Result in both builds |
|---|---|
| Source inventory | 2,002 proof and focused test inputs matched their edition's hashes |
| Library and paper | 1,979 library modules with 51,293 declarations and 22 paper modules with 163 declarations |
| Allowed axioms | 51,456 declarations checked, including 24,125 internal names. Only `propext`, `Classical.choice` and `Quot.sound` permitted |
| References | 629 index entries and 23 supplemental locations, 59 direct references, 20 change and property pairs |
| Scoped dependency and interface tests | 15 scripts, 409 distinct control names, 842 required and 414 excluded occurrences |
| Additional named checks | Eight scripts, 285 names for the interleaved service |
| Object stability | All 1,979 library object hashes unchanged within each tree during the audit |

## Separate comparisons

The producer checked historical object digests before comparing the identified library with the earlier 1,879 modules and 100 additional modules. All 51,293 declarations matched in both directions. The comparison covered 49,505 available expression values. The remaining 1,788 had no such value.

The [full comparison](../Review/Compare.lean) also loads the paper modules, verification root and audit runner. It found zero missing and zero different declarations between the identified and review builds. It checked 51,470 declarations, including the runner, with 49,664 expression values and 1,806 declarations without one. These checks cover module membership, names, origin, kind, universes, expression types, partiality, safety and available bodies. The private historical search paths and compiled objects are unnecessary for the default audit.

## Review copy

An earlier draft changed the length of the first-party header by two bytes. Lean retained the shifted source positions in the generated equation proof for `Socket.collectCost._unary.eq_def`. The comparison detected the difference and the draft was set aside. The final exporter preserves the exact width of each edited header and checks byte counts. The strict comparison remained unchanged.

Two [separate exports](../Review/README.md) produced byte-identical source archives. The tested review archive's SHA-256 is `22033710f1131f395d02f0330bf3159f0dede688d7a4a547d445d7eecbef54a4`. The extraction matched all 2,051 expected files. All 652 claim rows point to the distributed source digests. The only changes to Lean sources were first-party attribution edits. The third-party credits, license terms and modification descriptions were retained.

The review checks found no configured identifying markers. They cannot exclude recognition of previously public material. This record covers the tested archive only. It leaves the original manuscript index and paper-facing entries unchanged.
