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
### Scope of the application

VII.B scores the original accepted submission. Failed and suppressed attempts still enter the private nonce trail. The service comparison uses its public projection. Releasing a record makes it eligible for matching only under the entitlement rules. For a keyed holder, a point and vector drawn from two different rows do not suffice. The expanded roster must implement the public program with its own call accounting.

The BBS auxiliary draw is independent of the earlier candidate, conditional on the issuer. Its signature is private to the reporting client. The internal simulator uses the derived pair. The service exposes neither the signature nor a corresponding entitled row. A game revealing that signature would need a separate analysis.

### Reply width and tree evidence

The V.B search omits the original reply when shuffling. The bound counts it. The incompatibility cover includes every incompatible word, and compatibility must be irreflexive. [The singleton regression](../Audit/Sanity/Attribution.lean) gives width zero under the other reading and miss probability one. See G05 in [PaperGaps](../Evidence/PaperGaps.tsv).

[Lem.multiRound](../CredProofs/Paper/Generic/Recovery.lean) names the separate fixed-tape tree result linked by V.B and D.C. Its layout, success predicate and K′ expression come from the cited snapshot. Applying the pair-replay bound alone cannot provide this multiround cost.

### Review conventions

* **IV.B and Appendix B.** The family challenger supplies the commitment parameter and all family parameters. An individual member challenger supplies only that member’s parameter. The auxiliary tape samples the commitment parameter honestly and includes the other member parameters and original prover tape. Family acceptance identifies the submitted parameter with that draw. The member theorem must cover this tape. See [CR-1](../Evidence/PaperGaps.tsv) and the [identification lemma](../CredProofs/Theory/Composition/Members.lean).
* **IV.C.** The scheme fixes the initial law and signing transition. The client can branch on public admission and responses. Its admission inputs exclude signing state. Only the scorer reads the complete log and compares the entire vector.
* **IV.D and Appendix B.** Conditional independence follows from the actual setup and presentation draws. The refusal-aware comparison also applies when local completeness is imperfect. The perfect-component specialization states both zero failure and the same privacy sum.
* **V.C and VI.A.** History comparison starts with one fixed held input. The public simulator never receives that credential. For predicate removal the smaller simulator is fixed for the public question before selecting a valid larger input.
* **VII.C.** The verifier oracle receives even resubmitted packets and uses the same keyed decision and table procedure in both experiments. Its four reads count toward the earlier table size. The conditional statistical distance covers the packet and table jointly. Proving the profile-specific assertion that every released simulated packet passes still belongs to the provider, as recorded under [U22](../Evidence/Obligations.tsv).
