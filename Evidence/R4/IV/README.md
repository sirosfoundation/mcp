# Section IV · proposed proof layout

Review input `5406e4f5b9b457d64fed9016317768d41de095f5` follows paper `7b11d99243130e4bed22da44c339080318241b19`. These are reservations only. No statement, proof, audit, import or build setting changes here. This plan supersedes the earlier candidate names for Section IV and Appendix A.A–C. The [R3 review](../../R3/Response.md) and any subsequent statement decision take precedence.

| Map | Contents |
|---|---|
| [Modules](Modules.tsv) | Three P1 probability modules and twelve P2 composition modules, in dependency order. Eight P3 destinations are reserved for later scheme work. `imports` lists proposed direct imports. `obligations` identifies relevant owners in the [obligation register](../../Obligations.tsv). |
| [Targets](Targets.tsv) | Five named statements and 28 supporting statements from [I06–I19 and X01](../../Targets.tsv). Each row gives the source location, one owning module, one proposed proof name and the exact matrix conjuncts that use it. Only the five named rows reserve registry aliases. |
| [Port names](PortNames.tsv) | 60 distinct references at `40fe5d30`, with file hashes and 61 dispositions. One source has two destinations. No row constitutes an implemented port. |

## How to read the plan

Trace `Th.issue` from its definition to the proposed `Theory.Composition.Issuance` proof. Its public-log criterion is `Lem.vectorExplains`. Its actual public client is checked by `Lem.forwardLaw`. The latter concerns joint laws including the log, even though the client never reads that log. The signing cap is already an index of the forwarded client. The wider resource budget still governs the reader and reduction classes.

The five new supporting blocks since the earlier plan are `Lem.memberComplete`, `Lem.vectorExplains`, `Lem.bridgeKnowledge`, `Lem.bridgeIssue` and `EditRule.instantiate`. Four other blocks already planned under VI belong to IV.E here. These are `attachFailure`, `attachPrivacy`, `extendKnowledge` and `extendIssuance`. Their matrix entries will point to the same proofs. Use the rebuilt scope and dependency list for unchanged blocks too.

1. Begin with [probability](../../../CredProofs/Lemmas/Probability/README.md), opening alignment and completeness.
2. Establish the two marginal laws and knowledge under joint family qualification. The individual-member route has a separate owner.
3. Issuance and privacy can proceed separately. Only the optional Appendix A.C route needs an earlier opening reader.
4. Close Section IV.E and the member specializations. Stop after the Section IV checkpoint. No Section VI proof is a prerequisite.
5. The [scheme reservations](../../../CredProofs/Security/README.md) are independent. In particular a keyed verifier does not meet the public verification premise just because both are represented in this project.

## Source decisions

The 61 rows identify five possible direct ports, 40 adaptations to check, two uses of the same bundled source, 13 comparisons and one cap carried by the type. The four names that occur in both planning tables are the two Appendix A.C conclusions and the two adversarial extension conclusions. Each such pair refers to one prospective declaration. There are no additional proof aliases for these helpers.

* Use the old source as a reference only. Confirm its hypotheses, input distribution and conclusion at the reviewed definitions before reusing its proof. For each actual port, record the old qualified name, version, file, line, digest, new qualified name and destination line in the [active register](../../Provenance.tsv).
* A blank destination means no standalone port. For instance, the earlier combined extension theorem divides into two proofs because the two admitted program classes differ. The earlier theorem that extends a whole reader is only a comparison for the family-first route.
* All 28 active source-link occurrences in IV and Appendix A.A–C are accounted for by 25 distinct original declarations. A locator confirms where to look. It establishes no theorem equivalence.

## Checks and hold point

The static check matched the 138 [R3 input digests](../../R3/ValidationInputs.sha256), source anchors, provider IDs, named reservations, current targets, matrix references and original declaration locations. The proposed graph has 55 direct edges. Its transitive closure respects the existing [layer table](../../../Audit/layers.py). All targets are visible from their proposed owners. No proposed proof module is reachable from `CredProofs.Statements`.

The current audit and replay scripts deliberately expect the statement project alone. This is why the plan uses paths and manifests while review is pending. No placeholder Lean modules or admission mechanisms are present. Before implementation, reconcile the plan against the approved statement hashes. Keep the existing statement checks and separately check the future proof roots. A missing premise requires a decision before work continues on that result.
