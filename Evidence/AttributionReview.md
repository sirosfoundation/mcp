# CR-10 · Issuance support and logged recovery

**An accepted presentation can have a successful issuance behind it even when the reader cannot tell which vector was issued.** L1 shows this for one wallet. L2–L4 give sufficient conditions for carrying a recovery bound through predicate addition.

[Four statements](../CredProofs/Paper/Generic/LoggedRecovery.lean) · [Registered results](../CredProofs/Results/LoggedRecovery.lean) · [Proof map](Logged.tsv) · [Manuscript links](CR10Links.tsv)

## Three probabilities for one wallet

Fix an [early wallet](../CredProofs/Model/Early.lean#L29-L55) w and its signing cap. A possibly randomized reader E receives proof setup, the public issuer index, the saved wallet state and a fresh nonce. Only the scoring experiment retains the successful log. These are unconditional probabilities.

| Symbol | Event |
|---|---|
| U(w) | [Unsupported acceptance](../CredProofs/Model/Early.lean#L84-L88). No successful row explains the accepted submission. |
| K(w,E) | Opening miss. The presentation verifies but E fails to recover valid opening evidence on the corresponding [marginal tape and writer](../CredProofs/Model/Early.lean#L49-L58). |
| L(w,E) | [Logged miss](../CredProofs/Model/Early.lean#L71-L93). Early verification, including nonce agreement, accepts but E fails to return valid evidence whose entire vector occurs in this run's successful log. |

In [T7](../CredProofs/Theory/Requests/CR10Review.lean#L37-L51) write **ℓ** for the supplied upper bound on earlier **logged miss**. The unchanged Lean binder for ℓ in T7 is named `U`. In L4 the binder `U` bounds **unsupported acceptance**. The proof supplies T7 with ℓ = U + K.

## L1 · Distinct witnesses can explain the same submission

[Example.separation](../CredProofs/Theory/Attribution/CR10LogCheck.lean#L159-L164) fixes a [two-request wallet](../CredProofs/Model/LoggedExample.lean#L63-L70) that requests (true, false) and (true, true). A fair hidden issuer bit selects exactly one success. The wallet sees the replies but saves only unit. It commits injectively to the first coordinate, leaves the second outside both disclosures and commitments, and uses the sampled nonce. Authentication in this finite example requires only the first coordinate. Both candidate vectors are valid openings.

The verifier accepts for every setup and nonce. One row always explains the packet, so U(w) = 0. A constant reader choosing the first vector has K(w,E) = 0. The hidden bit selecting the logged row is independent of every permitted reader's observation and coins. For any one return, at least one of the two log choices disagrees. Thus **every** reader has L(w,E) ≥ ½. See [the wallet law](../CredProofs/Theory/Attribution/CR10LogCheck.lean#L83-L89), [the scoring law](../CredProofs/Theory/Attribution/CR10LogCheck.lean#L119-L126) and [the lower bound](../CredProofs/Theory/Attribution/CR10LogCheck.lean#L144-L156).

Perfect binding concerns the one committed coordinate. A wallet that saved the successful response index would give the reader a different experiment. This example makes no claim about all wallets, general issuer security, hiding or a concrete credential scheme.

## L2 and L3 · When opening recovery suffices

[logged_bounds](../CredProofs/Theory/Attribution/CR10LogCheck.lean#L34-L53) proves **U(w) ≤ L(w,E) ≤ U(w) + K(w,E)**. It assumes [publicVectors](../CredProofs/Model/Contracts.lean#L40-L42) and [uniqueness of the full vector](../CredProofs/Model/Logged.lean#L13-L17) among valid opened witnesses to each accepted submission for this wallet. This is a pointwise condition for all accepted setup and tape pairs. Multiple credentials and opening tapes for the same vector are allowed.

[Unsupported acceptance entails a logged miss](../CredProofs/Theory/Composition/Issuance.lean#L61). For the upper bound, take a supported accepted run where E recovered a valid opening. By full-vector record matching some explaining opening has a vector in the private log. Uniqueness forces the reader's vector to equal it. Any remaining logged miss lies in the union of unsupported acceptance and marginal opening failure. The [retained and public laws](../CredProofs/Theory/Composition/Issuance.lean#L40-L60) put those probabilities on the same run without revealing the log. No independence of the errors is needed.

[unique_of_full_coverage](../CredProofs/Theory/Attribution/CR10LogCheck.lean#L19-L31) gives one way to discharge uniqueness. For every accepted request, each signed position is disclosed or has a commitment. Equality follows from the disclosure or from **pointwise value binding** at that commitment. Equal commitments must imply equal values for every parameter. A bound on the binding advantage of admitted programs alone does not provide that premise.

## L4 · Substitution in S11

[loggedViaUniqueVector](../CredProofs/Theory/Attribution/CR10AttributionTransfer.lean#L12-L30) fixes the extended wallet w and uses **v = d.projectWallet g w**. The [actual projection](../CredProofs/Model/AdditionWallet.lean#L32-L42) keeps the signing cap, saves the independent added parameter with the earlier state and uses it to reconstruct the extended submission. The reader gets no signing secret or private log.

Suppose the earlier experiment satisfies publicVectors and the full vector is unique for v. Bound U(v) by U and K(v,E) by K, using **the same admitted E** on `g.marginal v` and `g.writer v`. L2 supplies ℓ = U + K for this E. T7 applies [S11](../CredProofs/Theory/Append/Logged.lean#L115-L122), yielding an admitted extended reader R with

**U(w) ≤ L(w,R) ≤ U + K + e + B.**

Here e bounds the added predicate's knowledge error and B bounds the admitted binding comparison. The [closure condition](../CredProofs/Model/AdditionWallet.lean#L58-L67) still ranges over every admitted earlier reader. It covers the actual projection, combined reader and comparison client. The proof uses the earlier logged bound without a second issuer reduction. L3 is an optional way to prove uniqueness. The example and bound establish neither its necessity nor the necessity of the S11 route.

## Assurance and source provenance

The [independent sources](LoggedOrigins.tsv) were compiled and replayed separately. The [pre-integration seal](Statements-Logged.sha256) at `f3601a26c2c1862c38f6b798649e34515eaeed2f` fixes the four reviewed types under their destination module names, the model and the four proposition definitions. All 14 theorem blocks in the two source files, including supporting lemmas, retain their reviewed text.

The first raw comparison B03 detected a generated name change. Lean includes the module name in fresh identifiers for anonymous lambda arguments. [The comparison](LoggedRelocation.tsv) records both raw hashes for each field. Compiling unedited source at the destination paths changed 49 such tags across seven model bodies and one in the type of `Example.separation`. The [relocation check](../Audit/logged_relocation.py) classifies exactly those tags, keeping the other name components and all other expression nodes fixed. B07 read a split model in the staging area after copying the build cache. B08 compiled the unchanged sources there after staging dependencies. The [integration check](../Audit/logged_surface.py) requires exact hashes at the destination, without normalizing the checked declarations.

[The graph](LoggedDependencies.tsv) retains all 2,090 original declaration records, then checks the 56 new records in six modules. Four negative controls remove uniqueness, remove admission closure, drop T7 or introduce a fresh forgery dependency. The audit rejects each mutation. All six modules passed individual kernel replay and the combined root passed fresh replay. Only `propext`, `Quot.sound` and `Classical.choice` occurred. The earlier 507 [inputs](RequestInputs.sha256) are unchanged. See [the full input manifest](LoggedInputs.sha256), [run receipts](LoggedRuns.tsv) and [reproduction commands](../README.md#checks).
