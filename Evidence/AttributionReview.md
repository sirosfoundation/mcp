# Review only · Issuance support and logged recovery

**Recommendation.** Include the three supplied results together as companion propositions if approved. State the distinction in one sentence near S11 and put the example and sufficient condition in the appendix. The source `CR10LogCheck.lean` was checked separately against CR-10. It does not enter the library, headline count, or S1–S12 manifest.

## What the three quantities measure

Fix **one** [early wallet](../CredProofs/Model/Early.lean) and its cap. Fix one possibly randomized reader E. The reader gets setup, public issuer index, saved wallet state and fresh nonce. The experiment retains the successful log privately for scoring. The quantities below are unconditional event probabilities.

* U is acceptance without any explaining successful row.
* K(E) is the miss for recovering valid opening evidence from the corresponding marginal tape and writer. The ordinary opening experiment scores presentation verification. Early acceptance additionally checks the nonce.
* L(E) is early acceptance without that reader returning valid evidence whose entire vector occurs in this execution's successful log.

### Why different witnesses matter

`Example.separation` (line 220) fixes a wallet making two requests for (true, false) and (true, true). A fair hidden issuer bit selects exactly one success. The wallet sees the replies but saves only unit. It commits injectively to the first coordinate, leaves the second outside both disclosures and commitments, and uses the sampled nonce. Authentication in this finite example only requires the first coordinate. Both candidate vectors are valid openings of the submitted commitments.

The verifier accepts for every setup and nonce. One row always explains the packet, so U = 0. A constant reader that chooses the first vector has K = 0. The hidden bit selecting the logged row is independent of every permitted reader's observation and coins. For any one return, at least one of the two log choices disagrees. Thus **every** reader has L at least one half. See `projected_law`, `score_law` and `every_reader` at lines 143, 180 and 205.

Perfect binding concerns the one committed coordinate. It cannot determine the missing coordinate. A wallet that saved the successful response index would present a different reader experiment. There is no claim of general issuer security, hiding, a weakness of a real scheme or a lower bound for all wallets.

### A sufficient bridge

`logged_bounds` (line 40) proves **U ≤ L(E) ≤ U + K(E)** under [publicVectors](../CredProofs/Model/Contracts.lean#L40-L42) and full-vector uniqueness among valid opened witnesses to any accepted submission for this wallet. This is a pointwise condition for all accepted setup/tape pairs. Multiple credentials and opening tapes for the same vector are allowed.

The first inequality follows from [unsupported_le_miss](../CredProofs/Theory/Composition/Issuance.lean). For the second, take a supported accepted run where E recovered a valid opening. By full-vector record matching some explaining opening has a vector in the private log. Uniqueness forces the reader's vector to equal it. Any remaining logged miss lies in the union of unsupported acceptance and marginal opening failure. The [retained and public laws](../CredProofs/Theory/Composition/Issuance.lean) put those probabilities on the same run without revealing the log. No independence of the errors is needed.

`unique_of_full_coverage` (line 25) gives one way to discharge uniqueness. For every accepted request, each signed position is disclosed or has a commitment. Equality follows from the disclosure or from **pointwise value binding** at that commitment. This binding premise requires equal values for every pair of equal commitments, for every parameter. A bound on the binding advantage of admitted programs alone does not provide that premise.

### Consequence for addition

As a mathematical corollary, for the particular projected wallet and admitted earlier reader of S11, the same uniqueness and record conditions give an upper bound **U + K(E) + e + B′** on the extended logged miss. Here e and B′ are the additional local knowledge and comparison allowances. S11's implementation and admission conditions still apply. The supplied file proves the bridge, with this substitution left as a paper inference. The example rules out inferring small logged miss from U and K alone in general. It does not establish that S11 is the only possible route.

The original external file passed strict compilation, ordinary and fresh kernel replay, an audit of its 48 declarations and named axiom checks for all three results. Only the standard three axioms occurred. See A01–A02 in [the check receipts](RequestRuns.tsv) and the [input digest](RequestOrigins.tsv).
