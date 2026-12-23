# Which proof establishes each cell?

These 20 cells concern **one fresh presentation under independent setup**. The [bounds and assumptions](../Evidence/Architecture/Assumptions.md) define the symbols below. The shared-oracle [applications](Paper.md#vii--concrete-installations) have separate experiments.

Each result combines a **generic bound calculation** in `Proofs` with **installation lemmas** that identify the distributions, witnesses and clients of this protocol. For example, the generic addition formula uses a bound on the probability that the retained checks pass and the new check fails. The original lemma [`Increment.additional`](../Lib/Socket/Credential/MatrixConditional.lean#L38) proves that bound for the actual sampler. This is the step to check again if the sampler changes.

Generic links below name the step recorded in the [matrix](../Evidence/Composition/Matrix.tsv). The last column identifies the decisive facts in the [original library](../Lib/Socket/Credential) and flags provider premises where applicable. Names omit outer namespaces. The [dependency table](../Evidence/Composition/Dependencies.tsv) records paths for a combined endpoint. A path alone does not say which of its four conclusions needs a lemma.

## Initial composition

[`Selection.assembleGeneric`](../Bridges/Composition/Endpoints.lean#L35) · I209 · `compose`

Each selected occurrence contributes its local error, including repeated selections. The public and issued clients have [separate eligibility checks](../Bridges/Composition/Clients.lean).

| Property | Error bound | Generic step in `Proofs` | Decisive installation facts |
|---|---|---|---|
| Completeness | 0 | [`Composition.complete`](../Proofs/Composition/Completeness.lean#L100) | [`Laws.complete`](../Lib/Socket/Credential/PortableComposition.lean#L29) is a provider premise for the core and every selected member. [`Providers.complete_iff`](../Bridges/ExistingDefinitions/Algorithms.lean#L69) identifies the typed honest execution. |
| Knowledge | α + Σε + β | [`Composition.knowledge`](../Proofs/Composition/Readers.lean#L25) | [`Selected.cover`](../Lib/Socket/Credential/SelectedKnowledge.lean#L54) reduces a miss on the accepted packet to a local miss or a binding conflict. [`Side.transfer`](../Lib/Socket/Credential/PublicAuxiliary.lean#L107) and [`Side.binding_eq`](../Lib/Socket/Credential/AuxiliaryKnowledge.lean#L40) give the scores. [`Composite.extraction`](../Lib/Socket/Credential/CompositeExtraction.lean#L74) and [`Typed.miss`](../Lib/Socket/Credential/TypedGame.lean#L113) identify the actual output error. |
| Issuance attribution | α + Σε + β + u | [`Composition.issuance`](../Proofs/Composition/Readers.lean#L35) | [`PrefixView.public_law`](../Lib/Socket/Credential/TypedPublicRecovery.lean#L48) and [`PrefixView.bad`](../Lib/Socket/Credential/TypedPublicRecovery.lean#L62) relate the issued reader to the same exposed trial. [`PrefixView.alternatives`](../Lib/Socket/Credential/TypedPublicAttribution.lean#L57) separates a miss from a forgery. |
| Privacy | δ + Σσ | [`Composition.privacy`](../Proofs/Composition/Privacy.lean#L59) | [`Laws.privateView`](../Lib/Socket/Credential/PortableComposition.lean#L31) and [`Commitment.PublicHiding`](../Lib/Socket/Credential/PublicHiding.lean#L45) are provider premises. [`Providers.private_iff`](../Bridges/ExistingDefinitions/Algorithms.lean#L59) identifies both full laws, including visible setup. |

For initial completeness and privacy the original inputs are **assumptions**. In the [honest bridge](../Bridges/Composition/Honest.lean#L60), the two equivalences use [`Providers.samples_eq`](../Bridges/ExistingDefinitions/Joint.lean#L17) to match the original [package sampler](../Lib/Socket/Credential/IndependentProduct.lean#L42). For comparison, the [original derivation](../Lib/Socket/Credential/TypedGuarantees.lean#L84) uses [`Typed.perfect`](../Lib/Socket/Credential/TypedGuarantees.lean#L52) and [`Typed.private_view`](../Lib/Socket/Credential/TypedGuarantees.lean#L62). These two earlier results are not premises of the new route.

For knowledge, [alignment](../Bridges/Composition/Reading.lean#L40) uses [`Abstract.recover_or_binding`](../Lib/Socket/Credential/AbstractAssembly.lean#L121) through `Selected.cover` to compare openings. [`Side.missed_bad`](../Lib/Socket/Credential/PublicAuxiliary.lean#L92) shows that a projected miss counts as a failure in the provider's game. These are the protocol facts behind the generic sum of errors.

## Add a predicate

[`Increment.addOneGeneric`](../Bridges/Reuse/Endpoints.lean#L69) · I215 · `add`

The new predicate uses existing commitments. The honest bounds require local guarantees on the supported inputs. For knowledge and issuance, the retained reader must return openings.

| Property | Error bound | Generic step in `Proofs` | Decisive installation facts |
|---|---|---|---|
| Completeness | F + (1 − F)γ | [`Observation.conditional`](../Proofs/Reuse/Restoration.lean#L92) | [`Increment.prior_valid`](../Lib/Socket/Credential/IncrementFamily.lean#L75) gives the old true input. [`Increment.pass_iff`](../Lib/Socket/Credential/MatrixAddition.lean#L29) splits verification. [`Increment.additional`](../Lib/Socket/Credential/MatrixConditional.lean#L38) charges the new check only when the old checks pass. |
| Knowledge | τ + ε + β | [`recoverAt`](../Proofs/Recovery/Join.lean#L8) | [`Increment.attach`](../Lib/Socket/Credential/MatrixAttach.lean#L34) joins the retained openings and new witness or reports a binding conflict. [`Increment.retainedFee`](../Lib/Socket/Credential/MatrixExtraProjection.lean#L76) and [`Increment.nextFee`](../Lib/Socket/Credential/MatrixExtraProjection.lean#L89) identify the two reader errors. |
| Issuance attribution | τ + ε + β + u | [`fromPrefix`](../Proofs/Recovery/Issuance.lean#L17) | [`Increment.attach`](../Lib/Socket/Credential/MatrixAttach.lean#L34) joins on the same vector. [`Relay.Issued.readerLoss_eq`](../Lib/Socket/Credential/TypedRelayAttribution.lean#L55) identifies the issued reader loss and [`PrefixView.alternatives`](../Lib/Socket/Credential/TypedPublicAttribution.lean#L57) checks that vector against the log. |
| Privacy | P + σ | [`Observation.rebuild`](../Proofs/Reuse/Restoration.lean#L15) | [`Increment.start_law`](../Lib/Socket/Credential/IncrementReal.lean#L41) and [`Increment.real_law`](../Lib/Socket/Credential/IncrementReal.lean#L48) reconstruct the actual joint draw. [`Increment.standard_law`](../Lib/Socket/Credential/IncrementStandard.lean#L38) appends the public simulation on the same commitments. |

## Replace the core

[`Exchange.reuseFamilyGeneric`](../Bridges/Reuse/Endpoints.lean#L21) · I233 · `replaceCore`

For each true new input, the honest comparison needs a valid old counterpart for the same request. The key can change. Recovery uses the replacement's own authentication argument and the eligible family readers.

| Property | Error bound | Generic step in `Proofs` | Decisive installation facts |
|---|---|---|---|
| Completeness | F + c + μ | [`Observation.retained`](../Proofs/Reuse/Projection.lean#L53) | [`Shared.baseLaw`](../Lib/Socket/Credential/TypedPluginView.lean#L52) projects the real packet. [`Shared.affectedLaw`](../Lib/Socket/Credential/MatrixSelective.lean#L22) bounds the change in that view. [`Reliability.coreFailure`](../Lib/Socket/Credential/TypedCompletenessTransfer.lean#L47) charges the replacement core. |
| Knowledge | α + η + β | [`recoverAt`](../Proofs/Recovery/Join.lean#L8) | [`Family.compare`](../Lib/Socket/Credential/MatrixBinding.lean#L41) checks the new authenticated vector against the family openings. [`Family.coreFee`](../Lib/Socket/Credential/MatrixFamilyRule.lean#L74) and [`Family.familyFee`](../Lib/Socket/Credential/MatrixFamilyRule.lean#L79) identify the projected errors. |
| Issuance attribution | α + η + β + u | [`fromPrefix`](../Proofs/Recovery/Issuance.lean#L17) | [`Family.compare`](../Lib/Socket/Credential/MatrixBinding.lean#L41) uses the new core. [`Relay.Issued.readerLoss_eq`](../Lib/Socket/Credential/TypedRelayAttribution.lean#L55) and [`PrefixView.alternatives`](../Lib/Socket/Credential/TypedPublicAttribution.lean#L57) apply to the new issuer and its actual log. |
| Privacy | δ + μ + P + ν | [`Observation.shift`](../Proofs/Reuse/Projection.lean#L45) | [`Shared.affectedLaw`](../Lib/Socket/Credential/MatrixSelective.lean#L22) bounds the real change. [`Shared.afterSwap`](../Lib/Socket/Credential/TypedPublicProjection.lean#L73) identifies the simulated change. [`Restore.simulated`](../Lib/Socket/Credential/TypedCoreRestore.lean#L50) and [`Restore.rebuild`](../Lib/Socket/Credential/TypedCoreRestore.lean#L90) restore the replacement core. |

The separate [`failureAlone` and `privacyAlone` results](../Bridges/Reuse/Core.lean#L74) accept the relevant projection distances as premises. The combined route above derives them under its coverage and cost hypotheses.

## Replace a predicate

[`Increment.replaceOneGeneric`](../Bridges/Reuse/Endpoints.lean#L111) · I237 · `replacePredicate`

For honest bounds, cover the retained request and witness at the same key, then attach the incoming predicate on existing slots. For adversarial submissions, qualify the retained and incoming readers separately.

| Property | Error bound | Generic step in `Proofs` | Decisive installation facts |
|---|---|---|---|
| Completeness | F + (1 − F)γ | [`Observation.conditional`](../Proofs/Reuse/Restoration.lean#L92) | [`Increment.projection`](../Lib/Socket/Credential/IncrementReal.lean#L74) and [`Increment.pass_iff`](../Lib/Socket/Credential/MatrixAddition.lean#L29) bound retained failure using a covered old input. [`Increment.additional`](../Lib/Socket/Credential/MatrixConditional.lean#L38) bounds the extra failure caused by the incoming check. |
| Knowledge | τ + ε + β | [`recoverAt`](../Proofs/Recovery/Join.lean#L8) | [`Increment.attach`](../Lib/Socket/Credential/MatrixAttach.lean#L34) combines the retained and new witnesses or reports a binding conflict. [`Increment.retainedFee`](../Lib/Socket/Credential/MatrixExtraProjection.lean#L76) and [`Increment.nextFee`](../Lib/Socket/Credential/MatrixExtraProjection.lean#L89) apply to the retained system and the incoming predicate. |
| Issuance attribution | τ + ε + β + u | [`fromPrefix`](../Proofs/Recovery/Issuance.lean#L17) | [`Increment.attach`](../Lib/Socket/Credential/MatrixAttach.lean#L34) uses the incoming predicate on the retained vector. [`Relay.Issued.readerLoss_eq`](../Lib/Socket/Credential/TypedRelayAttribution.lean#L55) and [`PrefixView.alternatives`](../Lib/Socket/Credential/TypedPublicAttribution.lean#L57) apply to the new prefix client. |
| Privacy | P + σ | [`Observation.rebuild`](../Proofs/Reuse/Restoration.lean#L15) | [`Increment.projection`](../Lib/Socket/Credential/IncrementReal.lean#L74) and [`Increment.erased_fake`](../Lib/Socket/Credential/MatrixRemoval.lean#L21) remove the outgoing component. [`Increment.real_law`](../Lib/Socket/Credential/IncrementReal.lean#L48) and [`Increment.standard_law`](../Lib/Socket/Credential/IncrementStandard.lean#L38) attach the incoming component. |

## Remove a predicate

[`Increment.removeOneGeneric`](../Bridges/Reuse/Endpoints.lean#L139) · I238 · `remove`

The honest argument needs a true extension to the larger system at the same key that preserves the retained request and witness.

| Property | Error bound | Generic step in `Proofs` | Decisive installation facts |
|---|---|---|---|
| Completeness | F | [`Observation.project`](../Proofs/Reuse/Projection.lean#L26) | [`Increment.projection`](../Lib/Socket/Credential/IncrementReal.lean#L74) preserves the retained honest law. By [`Increment.pass_iff`](../Lib/Socket/Credential/MatrixAddition.lean#L29), rejection by the retained checks implies rejection of the full packet. |
| Knowledge | τ | [`forgetKnowledge`](../Proofs/Recovery/Forget.lean#L9) | **Qualify the retained system again.** [`Relay.forget_error`](../Lib/Socket/Credential/TypedRelayGame.lean#L56) only drops opening data from an already qualified reader for that system. |
| Issuance attribution | τ + u | [`fromPrefix`](../Proofs/Recovery/Issuance.lean#L17) | [`Relay.Issued.readerLoss_eq`](../Lib/Socket/Credential/TypedRelayAttribution.lean#L55) requires the retained reader at the eligible prefix client. [`PrefixView.alternatives`](../Lib/Socket/Credential/TypedPublicAttribution.lean#L57) checks its result against the log. |
| Privacy | P | [`Observation.project`](../Proofs/Reuse/Projection.lean#L26) | [`Increment.projection`](../Lib/Socket/Credential/IncrementReal.lean#L74) and [`Increment.erased_fake`](../Lib/Socket/Credential/MatrixRemoval.lean#L21) give the real and simulated projections at the covered input. Dropping the component cannot increase their distance. |

The [removal proof](../Bridges/Reuse/Assembly.lean#L59) takes τ as a premise for **the retained system**. The matrix tag `family` identifies the kind of argument. It does not transfer knowledge from the larger conjunction. An existing qualification for exactly the retained system can discharge the premise.

## What every issuance row needs

The [accounting bridge](../Bridges/ExistingDefinitions/Issuance.lean#L38) uses [`PrefixView.alternatives`](../Lib/Socket/Credential/TypedPublicAttribution.lean#L57) to split failure on an accepted submission into a reader miss or forgery, [`PrefixView.credit`](../Lib/Socket/Credential/TypedPublicAttribution.lean#L36) to charge the actual forger and [`Issue.calls`](../Lib/Socket/Credential/TypedIssueForger.lean#L34) to preserve its signing cap. The target is a [successful logged vector](../Lib/Socket/Credential/TypedPublicAttribution.lean#L44) with valid authentication and matching openings and witnesses. Equality with the issued signature bytes is unnecessary. The permitted reader can see the exposed wallet state and nonce. The successful log stays with the challenger.
