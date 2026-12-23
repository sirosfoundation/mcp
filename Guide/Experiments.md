# Five settings and their data

[Model routes](../Evidence/Models.tsv) and [role obligations](../Evidence/Obligations.tsv) record the paper reading. The ledger in [Assumptions.tsv](../Evidence/Assumptions.tsv) links the main mathematical interfaces to that reading.

| Paper | Definition | What changes across runs |
|---|---|---|
| IV.B | Installation.trial, openedTrial | One post-setup request. The reader shares the original tape. Eligibility and knowledge apply before sampling that tape. |
| IV.C | Early.earlyRun, forward | Adaptive issuance independent of proof setup, followed by a fresh nonce. Only the challenger knows the log. Verification uses the supplied public key map. The full vector must be logged. |
| V.A | Ordered.real, simulated | On refusal the outgoing table is retained. The final verifier uses the actual submitted packet. A complete prefix must satisfy the release and acceptance condition. |
| V.B | Replay.original, trials | The post-nonce tape includes all prover and verifier query positions. A partner changes one reply. Every replay retains the same original submission and entitled prehistory. |
| V.C | History.real, simulated | The credential is sampled once, fresh preparations follow observer reads. A public simulator sees the configuration and the current request and table, with no credential argument. |
| V.D | Service.phase, execute | Private table, chronological successes and entitlement are distinct. A first successful corruption promotes its stored row once. A failed lazy signing call halts the strategy. |

The generic models permit parameters that must later be instantiated and checked. Arbitrary simulators or honest programs satisfying no hypotheses confer no guarantee. In particular, V.B charges actual public test events conditional on a supplied implementation of the tape and local extraction. V.D uses fixed per-request signing laws. It does not give the typed multi-credential controller separate verification privileges.

### Gate checks for a later reviewer

* Test finite empty and repeated selections, cross-member overlap, substituted key, issuer-dependent context and repeated legitimate records.
* For time and access, try swapping the nonce draw and an issuance, letting a delayed client act after refusal, or dropping a read from a failed display. Check each resulting law against the explicit fields and transition order.
* A valid interpretation of replay needs tags, layout, encoding, legitimate prior rows, pair readers and specific issuer or local residual predicates. A loss symbol is never a proof of a small bound.
* The pure auxiliary examples concern the model. The paper's scheme-specific claims are tracked separately.
