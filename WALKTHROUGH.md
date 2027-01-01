# Reading the evidence

Read the statements first. A proof about a typed experiment answers a particular question about that experiment. The [claim index](Evidence/ClaimMap.tsv) records conditions and any inference between the wording and the checked result.

## 1. Can an earlier extractor survive predicate addition?

In [Addition.lean](CredProofs/Paper/Generic/Addition.lean), read S1–S3 for projection and honest attachment. S4–S7 certify the enlarged suite at final budgets. S8–S11 take a different input, an earlier presentation reader. The reader must return openings of the submitted commitments. Recovering a valid credential alone would leave the new predicate disconnected.

* [S9](CredProofs/Theory/Append/Knowledge.lean#L112) applies the two readers to projections of one submission. Its proof bounds a miss by earlier opening miss, added predicate miss and a binding event.
* [S10](CredProofs/Theory/Append/Wallet.lean#L63) saves the additional public parameter in the projected wallet. [S11](CredProofs/Theory/Append/Logged.lean#L115) keeps the joint distribution with the successful log and the actual reader. [T7](CredProofs/Theory/Requests/CR10Review.lean#L37) substitutes a bound on that earlier miss.

For example, an age threshold and a maximum age could both read an already committed date. Section 6 below formalizes two encoded cutoffs using the shared oracle model. The link to calendar ages is external.

## 2. Why do the two routes matter?

[The finite example S12](CredProofs/Theory/Append/Separation.lean#L56) gives both the original and extended presentation perfect opening recovery. The added predicate removes a previously accepted value and another survives. The credential proof rejects the troublesome input that defeats the standalone suites. [T4–T6](CredProofs/Theory/Requests/CR10Review.lean#L9) check the earlier outcomes and the unrestricted classes. The distinction concerns **which submissions are accepted**.

## 3. Why is privacy different?

[Opening-bit separation](CredProofs/Theory/Reuse/Opening.lean#L52) fixes one honest system. A fresh opening bit is random in the complete presentation. The local statement is the same when the witness fixes the bit to either value. A single local simulator must cover both. Its worst error is at least one half although the joint simulator is exact. Here the distinction concerns **the distribution of honest executions**.

## 4. Does covering honest inputs protect against malicious submissions?

[Knowledge separation](CredProofs/Theory/Reuse/Separation.lean#L190) tests a defective predicate checker masked by the original authentication relation. Honest views still match, yet the replacement admits a submission without a witness. This example makes no claim about a qualified DATE reader. [Flag separation](CredProofs/Theory/Reuse/Flag.lean#L114) tests a different premise, missing coverage in a privacy transfer.

## 5. Is existential issuance support sufficient?

[The per-wallet experiment](CredProofs/Theory/Attribution/CR10LogCheck.lean#L159) admits a supporting logged record but can hide which vector was issued. An opening reader with zero marginal miss can still fail to name the logged vector. [The bounds](CredProofs/Theory/Attribution/CR10LogCheck.lean#L34) compare unsupported acceptance U, logged miss L(E) and marginal opening miss K(E). Under public-vector matching and uniqueness, U ≤ L(E) ≤ U + K(E). [L4](CredProofs/Theory/Attribution/CR10AttributionTransfer.lean#L12) applies that comparison to S11. All terms concern the same projected wallet and admitted reader.

## 6. Can a signed date proof support a second cutoff?

Start with [PS](CredProofs/Applied/Extension/TwoDates.lean#L100) or [randomized BBS](CredProofs/Applied/Extension/TwoDates.lean#L110). Each takes its own earlier signed DATE guarantee and keeps the commitments and admission policy. [The interval argument](CredProofs/Applied/Extension/Window.lean#L101) reads both predicates on the same first committed attribute. [The additional opening bounds](CredProofs/Applied/Extension/Opening.lean#L68) use inclusion from the logged guarantee. They retain the same issuer cost.

To separate the logic from this application, compare [logged recovery](CredProofs/Theory/Oracle/Extension/Transfer.lean#L107) with [opening-only recovery](CredProofs/Theory/Oracle/Extension/Transfer.lean#L116). Both use the [actual projected program](CredProofs/Theory/Oracle/Extension/Profile.lean#L92) and the [joint partner and count law](CredProofs/Theory/Oracle/Extension/Law.lean#L66). The latter implication accepts an earlier opening guarantee alone. [The finite example](CredProofs/Theory/Oracle/Extension/Separation.lean#L143) explains why simply retaining acceptance can lose an earlier partner.

For comparison, follow the [overlapping pseudonym extension](CredProofs/Applied/Extension/Applications.lean#L149) through the same structural argument. The earlier, specialized [Route B proofs](Evidence/RouteB.md) remain available for the baseline citations.

## 7. Why can a difference proof succeed when the ordinary order is false?

The field elements −1 and 0 have difference 1, but their ordinary representatives are in decreasing order. Read the [exact arithmetic](CredProofs/Lemmas/DateDomain.lean#L39) and the [two projected writers](CredProofs/Applied/DateDomain/Separation.lean#L19). A reader satisfying the standalone contract on those commitments induces a competing opening. The [conditional separation](CredProofs/Applied/DateDomain/Extension.lean#L33) combines this observation with S9. Its positive side requires the authentication relation to exclude wraparound.

The [logged experiment](CredProofs/Applied/DateDomain/Logged.lean#L33) uses the successful-row policy instead. It retains the full projected wallet law and uses S11. [First-coordinate agreement](CredProofs/Applied/DateDomain/Support.lean) gives a separate opening result. This experiment supplies no common replay oracle and makes no concrete credential claim.

## 8. Does held PS privacy actually use BBS?

Start with [the two held-history proofs](CredProofs/Applied/HeldReuse.lean#L23), then inspect [the transfer](CredProofs/Applied/TaggedReuse.lean#L53) and [the dependency exclusions](Audit/Reuse.lean#L8). The public PS simulation preserves previous replies across failures. One held credential is drawn before the session. Only the auxiliary BBS comparison begins with an empty table. The audit requires the BBS privacy argument, partial projection and the local PS reconstruction, and excludes nine named direct-PS prefixes. Reachability alone is not a proof of runtime information flow.
