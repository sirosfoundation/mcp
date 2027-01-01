> Historical review of 9c20b147. Counts, identifiers P0/P1 and the earlier draft below apply only to that edition. Follow [PaperA.md](PaperA.md) for the integrated candidate and [Migration.tsv](Migration.tsv) for the current input draft.

# Paper A · scope, correspondence and counts

## Source revisions

| Input | Commit | Role |
| --- | --- | --- |
| P0 | `682204c2744a894140ebb00f8338fe166dc96a47` | Integration base |
| P1 | `d20850bcb5b56d66547f76c1fd5745f8fbce14fc` | Ten overlapping-application modules and associated checks |
| CR-10 | `333d32b4a60e35ce0ed629fcfd260374bd9a525b` | Historical common parent |
| Paper | `7ea7ccdf7f1b958ce22100b7ac4a7af2d5265f8f` | Reviewed dual-pin draft |

The [module list](Modules.tsv) has two hashes per file. All 411 P0 library submodules and ten P1 application modules are byte-identical to their source commits. The only other library file, `CredProofs.lean`, retains the original three lines plus one import. The source directories contain no previous checkout. All checkable mathematical content remains in the present tree.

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

The additional [overlapping Route B result](RouteB.md) concerns two of the three cores. It adds a pseudonym check to an existing signed DATE installation on the same slots. The concrete public-verification proof depends on each scheme's earlier signed theorem. The keyed result uses a different reader and accounting.

## Reading the index

* [Correspondence](Correspondence.tsv) separates mechanization from premises, editorial agreement and inference. [Headlines](Headlines.tsv) covers the 18 numbered statements. [Results](Results.tsv) gives the Lean names, ranges and registry aliases. Where there is no separate statement, the type of the declaration itself is the statement. A shared definition such as `issuedConclusion` is specialized by the indicated proof. Two supporting definitions in the 19 selected P1 entries are marked `data`.
* There are 162 navigational entries. They cover 106 original registrations, 30 S/Q/T/L items, 19 P1 items and seven application references. They are not 162 different paper theorems. In the 18 numbered rows, 15 have a direct statement and three are recorded conservatively as derived. For IV.E use S9 on the admitted writer and S10–S11 on the projected wallet with T7. For V.C substitute the retained equalities in the two replacement inequalities. For VII.A combine the two inequalities and the expected execution count packaged in `conclusion` and `resources`. There is no separate declaration for the typeset conjunction of these clauses.
* [The matrix](MatrixReview.tsv) locates every branch of `Paper.Reuse.cell` and `Matrix.reuse_case`. [The supporting arguments](AdditionMatrix.tsv) record the original results and additions. Predicate removal for knowledge and issuance uses a newly qualified surviving suite. Replacing a predicate can project an eligible extension and attach the new predicate on existing slots. Honest coverage alone gives no extraction theorem. The optional conversion route under core replacement has its own acceptance and extraction hypotheses.
* Use the current section numbers in [Results](Results.tsv), rather than historical section comments in the unchanged library. The manuscript now places core replacement in V and the shared oracle in VI. [Proofs](Proofs.tsv), [Matrix](Matrix.tsv) and the [historical inventories](Previous/) retain earlier numbering for provenance.

## What was compared

The [22 active manuscript files](Manuscript.tsv) determine the [314 occurrences](PaperLinks.tsv), including repeats, at 190 distinct targets. All 272 library links on P0, 28 route links on P1 and 14 audit links have their original target source files verbatim in this release. The preliminary 312-link working list missed one repeated PS and one repeated BBS link. It is not the release inventory.

[LinkReview](LinkReview.tsv) flags four citation corrections and four refinements, independently of whether the corresponding result is true. The main issues are links to the core replacement theorem for predicate replacement and a wrapper labelled with the name of its supporting lemma. The paper remains unchanged. When adopting the integrated release, both source macros can use the same revision. Update the historical dual-build paragraph in Appendix F. A revision of the manuscript needs its own fresh link comparison.

The review compares the mathematical scope of the statements, with particular attention to quantifiers, observations, resource classes and costs. Link checking, kernel checking and human assessment of prose have different purposes. A verified row records the scope assessment for this draft. It does not certify the text in Lean or represent sign-off by an independent person. The structural cross-checks can be run without access to the manuscript. To additionally check the reviewed draft against a read-only source directory, run `python3 Audit/references.py --paper /path/to/draft`.

## Inventory and dependency checks

| Scope | Modules | Distinct names | Theorem kind | Other | Raw entries |
| --- | ---: | ---: | ---: | ---: | ---: |
| Entire default library, scanned together | 422 | 7,385 | 2,899 | 4,486 | 7,466 |
| Audit and regression code, counted separately | 32 | 282 | 123 | 159 | — |
| Standalone shared-oracle route imports, included above | 144 | 3,010 | — | — | 3,025 |

The [scanner](../Audit/Scan.lean) deduplicates compiler-emitted names across modules. The 81 extra module entries do not add declarations. The theorem count uses Lean's `isTheorem` classification and includes generated theorems. The [full list](ScopeDeclarations.tsv) gives owner, kind, source range and direct-edge digest. A zero line means that the compiler supplied no range. The 202 declarations in the new ten modules include 57 theorem-kind names, 44 from explicit theorem commands.

The [486 closure records](Roots.tsv) include 314 theorem-kind roots and 172 other roots. All 443 original P0 roots retain their dependency digests. Type references carry a `t` prefix and body references a `v` prefix in the compiled `Scan.tsv`. Opaque theorem bodies are inspected. [The route check](../Audit/route.py) recomputes the original P1 closure digests in both the standalone and integrated environments. Those digests, including the two edge-cut tests, agree. The check is structural. It does not count dynamic invocations or prove the absence of all potential alternate implementations.

The [scope audit](../Audit/scope.py) compares the exact first-party source set, loaded modules, hashes, scope exclusions and declaration names. It rejects a reverse dependency from a retained library submodule into the extension. The [layer audit](../Audit/layers.py) checks 79 original statement/model modules, nine supplemental ones and the [13 pinned dependency checkouts](Dependencies.tsv). The [axiom list](AxiomSets.tsv) uses a dash for the empty set. The [audit root](../Audit/Release.lean) traverses 52,825 logical declarations including dependencies, rejects unsafe references and checks every first-party declaration against the three permitted axioms. The audit driver itself declares nothing.

The controls inject faults into copies of reports. Five test the scoped graph, three addition, three request closure and four logged recovery. Ten additional mutations test the two concrete Route B proofs. The total is 25 distinct cases. Repeating the route checks on two environments does not double it. The [sanity index](../Audit/Sanity/Cases.tsv) covers 106 positive cases, 14 negative anchors, a separate singleton-reply probe and 25 finite Python tests. The sanity checker counts 276 declarations in the other 22 test modules.

[Integrity](Integrity.tsv) lists all release files except itself, excluding Git and Lake working data. The commit and external release receipt bind the manifest. [Diagnostics](Diagnostics.md) records the checker limitation and exact review procedure. [Checks](Checks.tsv) and [RouteRuns](RouteRuns.tsv) are historical receipts. [Preflight](Preflight.tsv) covers development tests. Final clean-run receipts are external to avoid a self-referential release hash.
