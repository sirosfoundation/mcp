# CR-10 companion · honest bounds on request projections

The published parent is `97d6d51d4aad606496d9be3e7b4598f969e3b073`. This addition applies to §§IV.A, IV.D and IV.E of draft `fbc4af841896535bfcd2668395c5325220224f8f`. The [seven statements](../CredProofs/Paper/Generic/RequestScope.lean) and [registrations](../CredProofs/Results/Requests.lean) supplement the [CR-10 evidence](CR10.md). The CR-9 surface and S1–S12 retain their original source, proofs and hashes.

## What changes for a provider

The [local relation](../CredProofs/Model/Family.lean#L53-L59) checks a predicate and its selected openings. The request separately determines supported arguments, legal positions and how the selected commitments come from the public vector. Under the earlier sufficient hypotheses a provider could have to handle relation-satisfying inputs outside that interface.

For each supported commitment parameter, the new member-wise bounds range over **every well-formed request, every commitment vector and every local witness satisfying the relation at its projection**. For the core, use a projection of an [aligned statement](../CredProofs/Model/Presentation.lean#L106-L111) with the appropriate core relation. These remain uniform local bounds. The projected datum need not come from a globally eligible credential. A bound averaged over a wallet's actual traffic would be insufficient.

| Draft | Use | Inputs and conclusion |
|---|---|---|
| IV.A | Q1, Q2 | On an eligible input the total construction has zero preparation error and the stated core and suite stage bounds. The suite bound may be the sum of member failures. |
| IV.D | Q3–Q5 | Sum individual simulation errors, or use a joint suite guarantee. Direct dummy simulation keeps public hiding and simulator admission. It requires no perfect completeness. |
| IV.E | Q6 | Existing-slot addition with earlier failure F and new failure δ, both at most one, gives failure at most F + (1 − F)δ. |
| IV.E | Q7 | An earlier public simulator with error ε and a new local simulator with error δ give an admitted public simulator with error at most ε + δ. |

Q6 and Q7 use S3 on the same installed programs. The proof restricts a validity condition on the analysis of honest inputs. The simulator still acts on every retained output including simulated and off-support data. No additional input filter, successful-run conditioning or change of refusal behavior is used. The adversarial games, issuance and resource classes are unchanged.

[CR10Domain](../CredProofs/Theory/Requests/CR10Domain.lean) supplies a supported witness and zero errors on that supported domain. At an unsupported argument the local relation still holds, the real prover refuses, and the fixed simulator always returns a present proof. Both errors are one there. This distinguishes the two sets of assumptions. It says nothing about the best simulator for an unsupported argument.

## Why the distinctions differ

* **Privacy concerns the honest distribution.** In [the opening example](../CredProofs/Theory/Reuse/Opening.lean) both openings occur. An honest whole-view simulator samples their distribution. A standalone simulator must handle each fixed opening at the same public input, with worst-case error at least one half. [The visible-refusal extension](../CredProofs/Theory/Reuse/Visible.lean) remains exactly simulatable.
* **Knowledge concerns accepted adversarial submissions.** In [S12](../CredProofs/Theory/Append/Separation.lean) the required suite projection accepts a witnessless submission that the core rejects. Its reader fails with probability one. Opening recovery for the whole verifier is perfect. The extension has a surviving input and excludes an earlier valid one. This proves one direction of separation under the stated admissions. A different core might admit the rejected submission.
* **Completeness concerns the same honest experiment.** [Failure.retained_le](../CredProofs/Theory/Reuse/Failure.lean#L27-L31) bounds the retained suite's failure by the presentation failure under that same law. It provides no bound on arbitrary local inputs.
* **Attribution concerns a successful record on the actual run.** [The numerical S11 check](../CredProofs/Theory/Requests/CR10Review.lean#L37) requires the earlier reader's logged miss bound for the projected wallet with its enlarged saved state. The [attribution supplement](AttributionReview.md) proves when unsupported acceptance and marginal opening recovery suffice. In that account ℓ denotes the bound on logged miss named `U` in the original numerical check T7.

The comparison list in S8 has the new member's arity. The search for the first conflict can stop early. All arguments concern a fresh invocation in the independent setup model.

## Reproduction and scope of evidence

[Request map](Requests.tsv) · [Test map](RequestTests.tsv) · [Dependency checks](RequestDependencies.tsv) · [Input hashes](RequestInputs.sha256) · [Run receipts](RequestRuns.tsv)

The independent reviewer supplied the seven theorems. The source manifest at `f3847660784aa84fa0f6f755d2e33279a5e64c5e` fixes their original elaborated types and the new proposition definitions before integration. [The scoped implementation](../CredProofs/Theory/Requests/CR10Scoped.lean) preserves the proof code, normalizes an introductory comment and trims the final blank line. The domain test only loses its trailing blank line. The four anonymous review checks now have names. The [review input hashes](RequestOrigins.tsv) refer to the supplied files before these changes.

An exploratory comparison of proposition bodies to raw theorem types found a representation difference in Q6 and Q7. For the singleton slot Lean factors the nonzero instance for `Fin 1` into `reliableOnRequests._proof_1` when compiling the proposition definitions. The original theorem headers keep it inline. Unused premise binders in the proposition definitions have leading underscores. The two representations are recorded separately. All seven implementation type hashes match the original theorem headers exactly. Each registered theorem has the exact named proposition as its type and the corresponding reviewed theorem constant as its entire proof. Kernel checking establishes their compatibility.

All 502 previously checked build inputs are unchanged. The five added modules passed individual replay and the combined request root passed fresh replay. Earlier receipts apply to unchanged inputs. [The combined graph](../Audit/request_graph.py) checks all 2,045 parent records including type and value edges before examining 45 additional declarations. The collector loads parent modules first to preserve the original owners of six duplicate generated equations. Three negative controls check the well-formedness premise, the S3 proof dependency and the absence of an extra completeness requirement from Q5. The graph provides evidence about the stated sufficient conditions, without any minimality claim.
