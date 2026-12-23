# What a provider proves and what an installation must check

A family can contain one predicate. A proof for the family as a whole can exploit relations among its members. Selecting a subset requires a suitable guarantee for that subset. Independent member guarantees give one sufficient construction.

## Who supplies what

| Supplier | Mathematical obligation | Definition and checked use |
|---|---|---|
| Credential provider | Verify a credential on one vector. Prove agreement with the disclosed values and the exact openings in the selected slots. The predicate decides its own relation. | [Core.system](../../Spec/Credential/Core.lean), [head](../../Bridges/ExistingDefinitions/Providers.lean) |
| Family provider, individual route | Prove local laws for each selected method on its actual statement, ordered coordinates and auxiliary input. | [Family.member](../../Spec/Predicate/Family.lean), [installGeneric](../../Bridges/Composition/Endpoints.lean) and [installMembers](../../Bridges/StatementCorrespondence/ProviderUse.lean) |
| Family provider, direct route | On each eligible family prover, provide a reader of all required openings and witnesses on one submitted packet. Public setup is sampled by the game. The check compares the submitted common parameter with the sampled value. | [Family.joint](../../Spec/Predicate/Joint.lean), [joint_iff](../../Bridges/ExistingDefinitions/Joint.lean), [installJoint](../../Bridges/StatementCorrespondence/ProviderUse.lean) |
| Commitment provider | Hide values jointly with visible parameters when using the hiding route. Bound the actual permitted reporter for a conflicting pair of messages. Different opening coins alone do not constitute a win. | [Commitment](../../Spec/Credential/Core.lean), [hiding_iff and binding_iff](../../Bridges/ExistingDefinitions/Providers.lean) |
| Installation | Preserve common input and commitment positions. Show that projections are eligible and that every permitted reader pair yields an admissible joint reader and binding program. Prove the pointwise alternative and all four score equalities on the same trial. | [Comparison, Closed and Aligned](../../Spec/Presentation/Recovery.lean), [replacement](../../Bridges/StatementCorrespondence/Replacement.lean), [extension](../../Bridges/StatementCorrespondence/Extend.lean) |
| Issuer and installation | Keep the original run and score against the true successful log. Preserve the reader's view and the call cap, including refusals. Discharge the separate eligibility requirement for the actual prefix client. | [Prefix and Issuance](../../Spec/Credential/Issuance.lean), [live, accounting and faithfulReader](../../Bridges/ExistingDefinitions/Issuance.lean) |
| Native application | Produce compatible evidence for each required reader on the retained original, enforce the issuer policy and prove the relevant replay and resource bounds. | [Native](../../Spec/Predicate/Native.lean), [DATE and polynomial pseudonym](../../Applications/DatePm/Readers.lean) |

The independent-setup route gives the reader the corresponding prover's tape under its declared policy. A public reader need not be a transcript-only algorithm. The actual issuer state and successful log remain with the challenger. The early issuance specialization ignores proof setup. A more general prefix requires the stated joint exposure law.

For each cell see the [generic calculation and installation lemmas](../../Guide/Reuse.md) and the [current route table](../Composition/Matrix.tsv). For core replacement, [failureAlone and privacyAlone](../../Bridges/Reuse/Core.lean) expose the separate hypotheses. A proof of one property need not provide the other.

## What is reused

The table gives sufficient bounds in the independent-setup model for **one fresh presentation**. Each row abbreviates one precise implication in Lean. See [the full conditions](Operations.tsv). Every issuance entry also requires the specified signing budget.

| Operation | Honest failure | Knowledge error | Logged failure | Privacy error |
|---|---:|---:|---:|---:|
| [Initial composition](../../Spec/Presentation/Composition.lean) | 0 | α + Σε + β | α + Σε + β + u | δ + Σσ |
| [Add one predicate](../../Spec/Reuse/Predicates.lean) | F + (1 − F)γ | τ + ε + β | τ + ε + β + u | P + σ |
| [Replace the core](../../Spec/Reuse/ReplaceCore.lean) | F + c + μ | α + η + β | α + η + β + u | δ + μ + P + ν |
| [Replace a predicate](../../Spec/Reuse/Predicates.lean) | F + (1 − F)γ | τ + ε + β | τ + ε + β + u | P + σ |
| [Remove a predicate](../../Spec/Reuse/Predicates.lean) | F | τ | τ + u | P |

* **Earlier honest system.** F bounds its failure probability and P bounds its simulation error. The initial row assumes perfect completeness. The addition and predicate-replacement rows require F and γ at most one. They apply on existing commitments.
* **Credential and predicate costs.** α, c and δ refer to the installed credential's knowledge, failure and privacy. ε, γ and σ are the individual predicate costs. The sums charge every occurrence, even if a member is selected twice. η is the direct family knowledge allowance. τ is an opening-reader bound for the retained system, including the credential.
* **Removal requires requalification.** The knowledge entry assumes τ for the remaining system. [Forgetting openings](../../Proofs/Recovery/Forget.lean) only weakens the required output. The issued route also needs that reader guarantee for the actual prefix client.
* **Installation costs.** β covers one eligible final comparison. Earlier charges included in τ remain. u is the advantage of the derived issuer client, with its documented access and query cap. The exact conclusion bounds the failure of a recovered record and also bounds unsupported acceptance by inclusion. In the typed issuer game the matching item is a logged vector with valid authentication. Equality to the particular signature bytes issued is a stronger requirement.
* **Honest coverage.** μ covers the real predicate projection change. The selective bound charges the public commitment vector distance once and both local simulation errors for each affected predicate. Unpaid roles retain their selected messages and auxiliary inputs. ν covers the simulated projection change. The earlier witness must be valid at the same request. For dropping or changing a predicate, coverage preserves the retained request and witness including the key. Honest coverage supplies no knowledge bound on malicious inputs.

The installation rechecks the adversarial obligations for the final client. No previous authentication proof is a premise of the replacement recovery route. The family-only route does not require the predicates to hide their witnesses. Privacy has its own premises.
