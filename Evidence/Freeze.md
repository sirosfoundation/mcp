# Statement freeze for manuscript 20a2cb0

The mathematical source is 20a2cb00a1f53414e1f76ae8663ceab6cef3c1fd. The local tag freeze-20a2cb0 seals source commit 5cf1a52495eb1863f0ab5c3a4d01348f47fbe96c. The [manifest](Statements.sha256) has SHA-256 ab6f7ec29a6c74402a0f79d8985c65bfd14a40aad278a8a201b61acaef713c51. Each of its 85 file digests agrees with its committed blob. Earlier tags and the separate citation edition remain unchanged.

[Revision details](Repin.md) include all three approved changes. In particular IV.A uses the actual probability of each successful prefix. The ordinary freeze comparison uses the unmodified serialization of all 2,631 declaration types and bodies. Name substitution was confined to the comparison with the older module layout.

[Checks R666–675](Checks.tsv) include the control runs, diagnostic failures, 82 individual statement replays and a fresh root replay. All positive cases and negative probes passed after adapting the completeness projection example to the two products. The final audit checks 107 propositions, 21 interfaces, 20 matrix cases and 78 in-scope destinations. The approval covers the statements. Proofs and concrete realizations have separate checks.

## Earlier review history

## Initial statement freeze for manuscript 7b11d992

The approved source is `8508b9aeb945bc019efded38153b8ff41ac9098d`. The paper revision is `7b11d99243130e4bed22da44c339080318241b19`. Tag `freeze-7b11d992` adds the audit without editing a single statement input. The approval covers the definitions and conditions of the claims. It supplies no proofs or concrete implementations. The earlier review tables are kept as snapshots.

The original manifest has SHA-256 `af6daf3d460732c704d9cdcb65c4b17d715327dfff4e1359a07a08c6892a634b`. Both manifest digests include the final newline. The project keeps the pinned Lean compiler and package revisions. The statement root imports exactly 82 first-party modules including the root itself. The 82 sources, Lean toolchain file, Lake manifest and Lake configuration all match the approved Git blobs. Third-party declarations belong to the pinned libraries.

Run `lake build CredProofs audit` followed by `lake env .lake/build/bin/audit`. The driver runs [the checker](../Audit/freeze.py) first. It invokes [the inventory](../Audit/Freeze.lean) on the actual statement closure and compares a newly computed manifest byte for byte. It rejects a changed reference manifest before comparison. It has no update mode. No proofs are needed to run it.

Each declaration has two SHA-256 values over the UTF-8 compact JSON of the elaborated type and of the body or constructor data. The type record includes the declaration name and universe parameters. The inventory includes generated definitions, theorems, inductives, constructors and recursor computation rules. It retains binder annotations and metadata. Unsupported syntax metadata, missing declarations, forbidden constants and unexpected output fail the check. Source hashes also protect comments and whitespace. The ordinary audit still checks imports, provenance, closed propositions, matrix reductions, dependencies and axioms.

[Receipts](Checks.tsv) R375–R377 record the initial inventory and the independent recomputation by the ordinary audit. Three comparator controls, each mutating one digit in a disposable in-memory copy, rejected a changed source digest for Model/Early.lean and changed type and body digests for Th.issue. R371 records fresh kernel replay on the unchanged statement sources.

A change request must identify the item, its reason and the exact proposed diff. Obtain a separate approval before editing anything covered by this freeze. This also applies to formatting and documentation inside the source files. Retain the original tag and report any revised pin separately.

## CR-1 — Appendix A member challenge

The author confirmed that the individual challenger supplies only the member parameter. The auxiliary sampler draws the public commitment parameter honestly and puts it on the member prover's tape with the other parameters. At the family level the challenger supplies the commitment parameter and the whole family setup. A submission must carry that same commitment parameter to pass the family check. Local eligibility must cover the resulting tape.

The approved change restores the two files [Projection](../CredProofs/Model/Projection.lean) and [Members](../CredProofs/Model/Members.lean) from a03282d. The [scope register](PaperGaps.tsv) records CR-1 in place of M2. The earlier math review describes the superseded choice. The original freeze tag remains available. The member sanity case follows the restored challenger. No property statement in Paper changed.

The CR-1 source is `8213f2bd1a99b36dc946e5e158c053db491e1eba` and the local tag is `freeze-7b11d992-cr1`. The CR-1 manifest has SHA-256 `82a793179b9f481e66be977a52314514cf3cf4951adbe928b10fce93f0c4ec52`. All 2,631 declaration type hashes are unchanged. Only the bodies of `CredProofs.Model.Family.memberGame` and `CredProofs.Model.Family.occurrence` changed. The new statement closure can therefore have the same direct proposition hashes while asking for different prover admission. The differences are tracked through the bodies and the source hashes.

[Checks R435–R439](Checks.tsv) cover the revised build and dependency analysis, sanity cases, 82 module replays, fresh root replay, manifest generation and independent verification. These checks used the CR-1 manifest.
