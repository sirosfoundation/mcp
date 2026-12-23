# Section IV and Appendix A

[The checked targets](Targets.tsv) include five named results and 29 supporting statements. [Modules](Modules.tsv) records imports for the generic proofs. P3 rows reserve separate scheme work. [The registry](../../../CredProofs/Results/IV.lean) exposes the five names. All 34 implementations have the exact frozen proposition as their type.

| Question | Proof |
|---|---|
| What counts as a failure? | [Completeness](../../../CredProofs/Theory/Composition/Completeness.lean) retains preparation failures and charges later failure on reached successful prefixes. |
| Which openings agree? | [Openings](../../../CredProofs/Theory/Composition/Openings.lean) checks every selected occurrence and reports an actual pair of conflicting openings. Equality of coins requires a separate injectivity condition. |
| Who samples the commitment parameters? | [Members](../../../CredProofs/Theory/Composition/Members.lean) uses CR-1. The individual challenger supplies a single member parameter. Family acceptance identifies the submitted commitment parameter with the honest draw on the member tape. |
| Can a jointly qualified family stand alone? | [Knowledge](../../../CredProofs/Theory/Composition/Knowledge.lean) combines the actual projections at the chosen budget and charges one eligible binding client. [Corollaries](../../../CredProofs/Theory/Composition/Corollaries.lean) gives the separate route from individual knowledge and privacy. |
| Which issuer is used? | [Issuance](../../../CredProofs/Theory/Composition/Issuance.lean) keeps the real signing calls and successful vectors in the experiment. Only the scorer gets the log. The early wallet is independent of proof setup. A different valid authentication of the same logged vector is allowed. |
| What does simulation retain? | [Privacy](../../../CredProofs/Theory/Composition/Privacy.lean) includes the public setup, all commitments and refusals. Public hiding applies before the commitment vector is replaced. No shared oracle is assumed. |
| Which arguments extend? | [Attachment](../../../CredProofs/Theory/Composition/Attachment.lean) treats an existing-slot addition at a covered input. [Extension](../../../CredProofs/Theory/Composition/Extension.lean) checks presentation and issuance classes separately at the final budget. |
| Is the earlier credential reader required? | Only the optional [Appendix A.C conversion](../../../CredProofs/Theory/Composition/Bridge.lean) uses it. Its premises include an acceptance-preserving conversion and a seeded implementation of the actual admitted local reader. |

[Original planning list](PortNames.tsv) records candidates, including comparisons that did not become ports. [Proof origins](../../ProofPorts.tsv) identify the source, digest, destination and adaptation. Multiple rows can contribute to one destination. The source pin is a read-only reference, outside all Lean imports.

The statement-only audit checks the frozen manifest. [The proof audit](../../../Audit/Proofs.lean) checks each implementation against the corresponding constant, follows each headline name to its implementation and checks the axioms of every first-party declaration in the closure. [Replay](../../../Audit/proofreplay.sh) checks the 17 new modules individually and the whole proof root from scratch.

[The original input set](Inputs-cr1.sha256) corresponds to R446–R448 under CR-1. [Current inputs](Inputs.sha256) include the 520852fb surface, the two approved external P1 imports and the review headers removed. [Receipts R456–R458](../../Checks.tsv) record the build, replay and audit against the new statement freeze.
