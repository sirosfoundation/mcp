# Reading the evidence

Read the statements first. A proof about a typed experiment answers a particular question about that experiment. The [claim index](Evidence/Correspondence.tsv) records conditions and any inference between the wording and the checked result.

## 1. Can an earlier extractor survive predicate addition?

In [Addition.lean](CredProofs/Paper/Generic/Addition.lean), read S1–S3 for projection and honest attachment. S4–S7 certify the enlarged suite at final budgets. S8–S11 take a different input, an earlier presentation reader. The reader must return openings of the submitted commitments. Recovering a valid credential alone would leave the new predicate disconnected.

* [S9](CredProofs/Theory/Append/Knowledge.lean#L112) applies the two readers to projections of one submission. Its proof bounds a miss by earlier opening miss, added predicate miss and a binding event.
* [S10](CredProofs/Theory/Append/Wallet.lean#L63) saves the additional public parameter in the projected wallet. [S11](CredProofs/Theory/Append/Logged.lean#L115) keeps the joint distribution with the successful log and the actual reader. [T7](CredProofs/Theory/Requests/CR10Review.lean#L37) substitutes a bound on that earlier miss.

For example, an age threshold and a maximum age could both read an already committed date. The example illustrates the same-slot requirement. It adds no new credential application.

## 2. Why do the two routes matter?

[The finite example S12](CredProofs/Theory/Append/Separation.lean#L56) gives both the original and extended presentation perfect opening recovery. The added predicate removes a previously accepted value and another survives. The credential proof rejects the troublesome input that defeats the standalone suites. [T4–T6](CredProofs/Theory/Requests/CR10Review.lean#L9) check the earlier outcomes and the unrestricted classes. The distinction concerns **which submissions are accepted**.

## 3. Why is privacy different?

[Opening-bit separation](CredProofs/Theory/Reuse/Opening.lean#L52) fixes one honest system. A fresh opening bit is random in the complete presentation. The local statement is the same when the witness fixes the bit to either value. A single local simulator must cover both. Its worst error is at least one half although the joint simulator is exact. Here the distinction concerns **the distribution of honest executions**.

## 4. Does covering honest inputs protect against malicious submissions?

[Knowledge separation](CredProofs/Theory/Reuse/Separation.lean#L190) tests a defective predicate checker masked by the original authentication relation. Honest views still match, yet the replacement admits a submission without a witness. This example makes no claim about a qualified DATE reader. [Flag separation](CredProofs/Theory/Reuse/Flag.lean#L114) tests a different premise, missing coverage in a privacy transfer.

## 5. Is existential issuance support sufficient?

[The per-wallet experiment](CredProofs/Theory/Attribution/CR10LogCheck.lean#L159) admits a supporting logged record but can hide which vector was issued. An opening reader with zero marginal miss can still fail to name the logged vector. [The bounds](CredProofs/Theory/Attribution/CR10LogCheck.lean#L34) compare unsupported acceptance U, logged miss L(E) and marginal opening miss K(E). Under public-vector matching and uniqueness, U ≤ L(E) ≤ U + K(E). [L4](CredProofs/Theory/Attribution/CR10AttributionTransfer.lean#L12) applies that comparison to S11. All terms concern the same projected wallet and admitted reader.

## 6. Does Route B work for concrete credential systems?

[PS and BBS](CredProofs/Applied/OverlapReuse.lean#L14) literally pass their respective signed DATE theorem to [fromDate](CredProofs/Applied/RouteBound.lean#L73). Trace [the query-preserving projection](CredProofs/Applied/RouteRun.lean#L14) through [the retained partner law](CredProofs/Applied/RouteLaw.lean#L67). The additional verifier read need not leave equal final tables.

The [two transfer implications](CredProofs/Applied/RouteEvents.lean#L114) have different scores. The [numerical proof](CredProofs/Applied/RouteBound.lean#L46) invokes logged transfer. It derives the opening bound because failing to recover openings implies failure of logged recovery. Each of the two general implications can be used separately. [RouteB.md](Evidence/RouteB.md) gives the formulas, obligations and graph checks.

## 7. Does held PS privacy actually use BBS?

Start with [the two held-history proofs](CredProofs/Applied/HeldReuse.lean#L23), then inspect [the transfer](CredProofs/Applied/TaggedReuse.lean#L53) and [the dependency exclusions](Audit/Reuse.lean#L8). The public PS simulation preserves previous replies across failures. One held credential is drawn before the session. Only the auxiliary BBS comparison begins with an empty table. The audit requires the BBS privacy argument, partial projection and the local PS reconstruction, and excludes nine named direct-PS prefixes. Reachability alone is not a proof of runtime information flow.
