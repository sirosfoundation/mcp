# Scheme boundary at draft 3951da40

**G02 author decision.** Use the draft alone. The paper names schemes, citations and earlier implementations. A link does not give a new statement author permission to recover omitted choices from an older mechanization. All affected concrete declarations and conclusions remain pending. The coded layouts, guards and arithmetic have meaning without a wallet experiment. Checking a formula does not establish that a real program has that cost.

[ProfileGaps.tsv](../Evidence/ProfileGaps.tsv) records the first missing inputs against each approved application item, with source spans. The following column keys identify work that needs a separately approved mathematical source.

| Key | What that source must specify |
|---|---|
| BBS | BBS domain, key and fresh-exponent sampling, exact refusal branches, group equation and challenge addresses. Keep deterministic signing vectors separate. |
| PS | PS key, signing draw, randomized presentation and transcript encodings, including preparation and response sampling. |
| Sharp | Typed keyed validity and holder messages, nonzero tests, exact keyed signing and response laws, eligibility and address encoding. |
| DATE | DATE statement, range-proof prover, acceptance and compatible-pair reader including the exceptional branches. |
| PM | Ordered polynomial mask, scope and seed guards, public input encoding, reader, simulator and rejection branches. |
| Oracle | Digest derivation and full preimage/tag format per profile, reply decoding and exact wallet and simulator call sites. |
| Scoring | Actual record, reader, report and residual-event algorithms for each of the different provider games. |
| Ledger | Multi-credential controller, typed verification service and atomic credential disclosures. |

## What can be read now

* [Layouts](../CredProofs/Schemes/Layouts.lean) separates the range-only, disjoint and overlapping choices. In the disjoint case the polynomial reads signed positions (2,3). In the overlapping case it reads (2,1) and shares the second coefficient with DATE. The five-attribute example in Appendix C.A uses a third layout.
* [Allowances](../CredProofs/Schemes/Allowances.lean) records numerical expressions for each row in [Bounds.tsv](../Evidence/Bounds.tsv). Use positive scalar order and nonce count. The fourth row has extra verification access. Its disclosure cap counts credentials. None of the four rows constitutes an installation proof.
* Definitions of a generic interpreter or of a visible report do not specify a particular scheme. The BBS issuer-linked sample for the auxiliary comparison, the direct PS comparator and the keyed one-pass method are separate obligations. Counting prior *addresses* in an adaptive PS session differs from counting prior reply *words* for the keyed two-request comparison.
* The draft gives an example of mathematical eligibility in Appendix C.A. Whether the holders can actually present on the positive cases requires the signing and DATE algorithms. The same distinction applies to the honest success rates of Appendix B.

Changing this boundary requires an author decision and statement review. No executable, wire-format, deployment or physical-oracle equivalence is inferred.
