# Paper A verification and scope

Proof parent `333d32b4a60e35ce0ed629fcfd260374bd9a525b`.
Manuscript inspected `cde526e97883355a79ac787d771bcc12441fb2c6`.
The edition builds independently from source. Neither reference is needed
for the normal checks. The manuscript has not been revised here.

## What survives

| Area | Evidence and scope |
| --- | --- |
| Independent setup | [106 earlier statements](Proofs.tsv) across the full edition include the IV composition proofs. [20 cases](AdditionMatrix.tsv) cover five operations on four properties. Each row has its own premises. Removal may need renewed qualification. |
| Predicate addition | [S1–S12](Addition.tsv) give the attachment, both recovery routes and the finite applicability separation. [Q1–Q7](Requests.tsv) restrict honest inputs to reached requests. [T1–T7](RequestTests.tsv) are regression checks. |
| Issuance | [L1–L4](Logged.tsv) concern one wallet. A valid opening and existential issuance support can refer to different vectors. Under the public-vector and uniqueness hypotheses, logged miss lies between unsupported acceptance and that probability plus opening miss. L4 instantiates S11 on the projected wallet. No result guesses which individual presented a vector. |
| Shared oracle | [Ordered execution](../CredProofs/Theory/Oracle/Ordered.lean), [original pair replay](../CredProofs/Theory/Oracle/Partners.lean), [adaptive histories](../CredProofs/Theory/Oracle/History.lean) and [held PS](../CredProofs/Applied/HeldReuse.lean#L23) remain. A held credential is drawn once. The BBS comparison for PS privacy keeps the source pairing input in the auxiliary argument. Real prior tables, including failed attempts, remain. |
| Three cores | [Disjoint](../CredProofs/Security/Concrete/DisjointFamily.lean) and [overlap](../CredProofs/Security/Concrete/NativeRead.lean) reuse predicate extraction for compatible original evidence. PS and randomized BBS have public checks. The typed BBS# extension retains keyed verification and separate holder and validity evidence. Each application retains its own admission, authentication, context, replay and residual obligations. |

The challenger keeps the successful issuance log private and uses it for scoring. The
ordinary interactive law, pre-nonce issuer, common one-wallet record type,
held-credential history, single display and snapshot operations are needed
by the retained trials. The [fourth profile label](../CredProofs/Schemes/Allowances.lean#L18)
is used in the unchanged [keyed provider condition](../CredProofs/Schemes/Registration/Keyed.lean#L31).
It carries no controller. Code for online corruption, honest-holder rosters,
selective releases and multi-user applications is absent. [Five earlier
registered statements](Excluded.tsv) are omitted, including two comparisons used only for the reserved game
and the roster result. The ordinary service
primitives alone imply no multi-user theorem.

## Inventory

The counts below refer to first-party Lean code. Audit scripts are outside
the library. A module can emit a generated name also emitted by another
module. We count a declaration once by name, and separately give the raw
number of module entries.

| Scan | Modules | Distinct names | Entries |
| --- | ---: | ---: | ---: |
| Historical parent | 509 | 9,195 | 9,435 |
| This edition, all imports including the top root | 412 | 7,183 | 7,263 |
| Concrete results alone | 382 | 6,833 | 6,889 |
| S inventory | 97 | 2,045 | — |
| S plus Q/T | 102 | 2,090 | — |
| Combined IV/VI and S/Q/T/L inventory | 108 | 2,146 | — |

The inventories overlap. Do not add their counts. Of the 7,183 names, 2,842
are Lean theorem declarations (including generated ones) and 4,341 are
other declarations. There are 411 submodules, of which 79 are earlier
statement and model inputs and nine are supplementary statement and model
inputs. The sole top-level file has three imports and no declarations.
[The module map](Modules.tsv) records 390 byte-identical modules, 22
scoped files and 97 omitted files. [Declarations](ScopeDeclarations.tsv)
include module, kind and source range. A zero line is an unavailable
compiler location.

The earlier registration has IV 34, V 10, VI 24 and VII 38, including
15 named aliases. The [30 additional entries](CR10Links.tsv) are 12 S,
seven Q, seven T and four L. There are **30 Lean audit files**, seven
checks plus 23 sanity modules including the sanity checker. The latter
checks 276 declarations in the other 22 test modules. [The case map](../Audit/Sanity/Cases.tsv)
has 106 positive cases and 14 rows with a negative anchor. The run also
checks the [singleton-reply probe](../Audit/Sanity/Attribution.lean#L193) and 25 finite Python tests.

## Dependency and integrity checks

* [Scan](../Audit/Scan.lean) checks every first-party declaration, including
  opaque theorem bodies, for admitted or unsafe material and checks
  `Lean.collectAxioms` against `propext`, `Classical.choice`, and `Quot.sound`.
  [Layer checks](../Audit/layers.py) enforce the import rules and verify
  the 13 package checkouts against the Lake manifest.
* [The 443 review roots](Roots.tsv) include 292 theorem names and 151 other
  names. Each has a transitive declaration count, module count and digest of
  first-party type and body edges. The inventory covers every retained named
  result, supplement and in-scope proof link. [The scope check](../Audit/scope.py)
  compares *all* loaded first-party modules with the source tree, checks their
  hashes and recomputes the roots. The supplied 56-target review detected all five comparison controls on
  the parent. The [adapted check](../Audit/PaperAReview.lean) requires all
  five names to be absent in this edition.
* [Reuse checks](../Audit/Reuse.lean) report 33 closure checks, 193 required
  references, 371 exclusions, 746 declaration-prefix and 746 owner-prefix
  exclusions, 29 boundary checks and 14 positive link checks. Ten public
  program roots exclude 33 private operations. [Concrete](../Audit/Concrete.lean)
  checks exact proposition references and named implementation links.
* Negative graph controls deliberately alter copies. Five add a forbidden
  dependency below the held-PS root, three alter S9/S11/S12, three alter
  Q2/Q5/Q6, and four test logged recovery. All 15 were rejected for the
  intended reasons. The earlier parent check also recognized five genuine
  positive controls. No fabricated proof is admitted.
* [Comparison with the parent](../Audit/references.py) checked the kinds and
  direct first-party dependency sets of all 7,183 names. Removing the earlier
  budget code caused Lean to attribute a shared generated proof to
  `heldFee`. [The name change and five referring declarations](GeneratedName.tsv)
  are the complete adjustment for that comparison. Dependency equality alone
  does not establish syntactic equality of proof terms or fidelity to prose.

## Kernel replay

[Run receipts](Checks.tsv) record UTC, memory caps, peaks, duration, exit
status and digest of each selected log. Colons delimit digest bytes. The
final Linux build used Lean 4.36.0 with empty first-party output and the
pinned external dependencies cached. Build time was 64.11 s, followed by
364.35 s for individual checks of 411 submodules and one integrated fresh
replay. The combined job peaked at 3,991,379,968 bytes. The audit and sanity
runs took 20.99 s and 23.18 s respectively. Lake emitted package import advisories on older-style imports. No
new trust mechanism was used. The final inventory pass expanded
the reviewed roots from 441 to 443 and added the S9 negative control.

Two additional diagnostic attempts with bare `leanchecker -v CredProofs`
segfaulted, including with one worker. This mode also selects descendant
modules by prefix. The cause is unresolved. Both failures are in the run
record. The [replay script](../Audit/replay.sh) checks every submodule
and checks the complete closure of the import-only root in the checker's
`--fresh` mode. Both passed. The audit independently requires that the
root declares nothing. No failing module was skipped.

## Manuscript handoff

The [22 active source files](Manuscript.tsv) give [18 named results](Headlines.tsv).
Sixteen have checked implementations here. The other two are `th:multiuser`
and `prop:after-shows`. [All 413 link occurrences](PaperLinks.tsv) are listed
in source order, including repeated uses. Of 396 proof links, 288 remain
and 108 point to omitted work. Of 17 audit links, 15 remain and two are
reserved. A surviving line can support a narrower statement than its
original paragraph. Use the scoped column for revised line numbers. The
one retained proof line that moves is `Four.support_read` at line 38
instead of 37. Several audit positions move too.

| Manuscript location | Change for a scoped version |
| --- | --- |
| Abstract 32–35, introduction 40 and 104–110, related work 63–68, conclusion 9 and 19–24 | Remove the supporting multi-user claim. End the shared-ROM theorem range at the history theorem. Keep single-wallet recovery, cross-core extraction and held PS privacy. |
| Preliminaries 76–79 and 120–123, secure composition 182–186 | Remove the corruption log and honest enrollment comparison. Retain the successful pre-nonce log and separate issuer assumptions. |
| Shared oracle 9–10, 106, 191–193, 262–263 and 265 onward | Keep ordered execution, replay and adaptive history. Remove controller-specific query growth and the interleaved game. |
| Applications 89 onward and recovery appendix 165 onward | Reserve the second application subsection, associated tables, comparison with other security models, and proofs for the interleaved game. Preserve single-wallet costs, compatible-pair hypotheses and the distinct layouts. |
| Proofs appendix 7, 65–71 and 660 onward | Remove the multi-user proof and its notation. Keep any single-holder key notation still used. |
| Cores appendix 32 | For distinct issuer and holder bases cite the [single-display premise](../CredProofs/Security/Concrete/SharpReply.lean#L54). It is a condition, not a proof of secure generation. |
| Privacy appendix 189–191, 228–241 and 257–262 | Remove the attribution observer comparison. The [one-display contact and simulation bounds](../CredProofs/Security/Concrete/SharpPrior.lean#L47) remain under their own hypotheses. They do not prove interleaved attribution. |
| Mechanization 4–46 and 68 onward, evidence appendix 3–10, 50–65, 120–136, 156 and 189 onward | Update pin and counts only if adopting this edition. Drop the excluded row and audit claims. Use the scoped commands and timing above. The old release scripts and historical ledgers stay with the parent. |

To reproduce the optional cross-check after the normal audit, provide the
two original revisions as separate read-only directories. The parent scan
is output from this edition's unchanged `Audit/Scan.lean` run with the
built parent on the Lean path.

```sh
python3 Audit/references.py --paper /path/to/manuscript --parent /path/to/parent \
  --parent-scan /path/to/parent-scan.tsv
```

The scoped tree needs no new theorem about the reserved experiment. A
separate recovery extension, if cited, concerns the overlapping public
layout only. It leaves the independent-setup proofs unchanged.
