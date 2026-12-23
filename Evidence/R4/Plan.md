> Historical planning input for the earlier 099af6f surface. Counts, destinations and candidate names are provisional. Read [the R3 response](../R3/Response.md) first. No proof phase started.

# R4 plan for the generic results

**Proposed during R3. No proof has started.** The review input is `099af6fca1f0ae885a5cc99eacf9736b40b17056`, against paper `7b11d99243130e4bed22da44c339080318241b19`. The historical source for all candidates is `40fe5d30f05f304a9a5926b826bfc3337ccf9577`. R3 findings and any subsequent owner-approved statement freeze take precedence over this plan.

| Checkpoint | [Named results](../Environments.tsv) | Other generic statements | First decision |
|---|---:|---:|---|
| IV. Composition | 5 | 19 | Can the actual projected games preserve the submitted packet and tape under the two different closure hypotheses? |
| VI. Reuse | 7 | 19 | Can each operation be justified with the indicated projection, coverage or fresh qualification? |
| V. Shared oracle | 4 | 7 | Does shuffled search admit both the first-acceptance and execution-cost calculations? |

[Worklist.tsv](Worklist.tsv) assigns each of the 61 candidate propositions to one group and proposed P2 module. Grouping indicates where to review the statement. Actual dependencies remain to be checked. The 20 [matrix](../Matrix.tsv) cells refer back to the same propositions. The 26 concrete statements, including VII.C `prop:after-shows`, stay outside R4.

[Provenance.tsv](Provenance.tsv) expands the source selections below to one row per old declaration, with its qualified name, file, line, file SHA-256, affected labels and proposed change. Filter by an exact space-delimited token in `r4_labels`. Each source is recorded once even if several targets use it. The 114 entries across 70 files comprise 8 likely direct ports, 96 adaptations to evaluate and 10 comparison-only references. Select the smallest sufficient subset during implementation. Destination names and modules are provisional. A comparison-only row has no destination. No record has been added to the [actual port register](../Provenance.tsv).

## IV · Composition

| Target and paper lines | First sources to examine in 40fe5d30 | Work required by the candidate |
|---|---|---|
| `Th.complete` · 14–29 | `MenuReliability.union_event`, `IndependentCompleteness.packages_failure` | Account for the first failure in preparation, core and remainder, conditional on the reached successful prefix. Preserve the state passed to the remainder. Derive the independent specialization and zero-error case separately. |
| `Th.knowledge` · 53–71 | `MatrixFamilyRule.leftLaw/rightLaw`, `MatrixBinding.compare`, `MatrixJoin.bound`, `MatrixFamilyRecovery.recover` | Fix budget and classes, then the admitted writer, then the reader before the random draws. Use the same submission for both readers. Qualify the final comparison once. Distinct messages matter for binding. Equality of blinding coins needs its own premise. Derive the opening-preserving and ordinary claims under their respective reader classes. |
| `Th.issue` · 145–169 | `TypedPublicPrefix.public_trial`, `TypedIssueForger.public_law/calls`, `TypedPublicAttribution.alternatives/loss` | Use the setup-independent early phase and public vector condition. Preserve the actual returned state, nonce and successful log in the analysis. Keep the log private from the client. Check the separate issuance closure and cap. Bound failed recovery on accepted originals, then unsupported acceptance by inclusion. |
| `Th.directPrivacy` · 211–226 | `PublicHiding.supported_law`, `AbstractCommitment.vector_hiding`, `PublicParameters.twoStage_privacy` | Fix one eligible public dummy simulator before the inputs. Derive the visible factorization, keep both optional answers, and charge the two conditional simulation errors. Apply independent product bounds only for the corresponding member specialization. |
| `Lem.rebuild` · 300–307 | `AdaptiveSession.postprocess` | Use the same randomized continuation on both retained observations. The two reconstruction errors are separate. Predicate addition applies this rule in VI. |

Run the honest and knowledge work in order. Once the common projections are established, issuance and privacy can proceed independently. **Stop for review after IV.**

## VI · Reuse

| Target and paper lines | First sources to examine in 40fe5d30 | Work required by the candidate |
|---|---|---|
| `Lem.optionalTransfer` · 130–144 | `Erasure.byComplement`, `OptionalTransfer.unmask/transfer` | Use event-wise domination on both sides. Charge the real missing mass once. Retain the intermediate bound before applying IV.E. |
| `Lem.sandwich` · 175–180 | `TypedPrivacyTransfer.necessary/sufficient`, `TypedCoreRestore.rebuild` | Projection gives the lower bound for every simulator. The upper bound needs the actual reconstruction premise and the new core's local simulator. Check the dummy instance separately. |
| `Th.reuse` · 225–242 | `TypedCompletenessTransfer.inheritAt`, `TypedPrivacyTransfer.inheritAt/inheritAll` | Derive the two implications separately. Reliability uses the new average head failure and costs F + μ + δ. Privacy fixes both simulators and uses a single eligible old counterpart at the same request for both comparisons, costing ε + μ + ν + δ. |
| `Cor.selected` · 270–277 | `RetainedBlinding.retained`, `TypedPluginSwap.sameSelected`, `TypedPublicProjection.afterEqual` | Retain openings at unchanged selected positions, including overlaps. Use public hiding for the others. On the simulated side require a common dummy and family simulator. Keep the Appendix D cost identities separate. |
| `Cor.fail` · 293–300 | `TypedRetainedRejection.whole_split`, `TypedConditionalFailure.conditionalBound` | With b = min(1, F + μ), use the fixed failure bound on survivors and δ ≤ 1 for b + (1 − b)δ. The average bound from `Th.reuse` alone does not suffice. |
| `Prop.bit` · 321–325 | `OpeningBit.exactLaw/local_law/worstCase` | Sample the opening in the full experiment. Fix the local statement before every randomized simulator, then choose the adverse opening. Check the fair draw and the optional outputs in the new types. |
| `Prop.flag` · 343–347 | `HiddenFlag.oldOnly/exactOld/distinguish/anySimulator` | Cover all old keys, inhabit the old game, exhibit both new witnesses at one input and check the retained gap against every eligible old row. This is a finite example about the coverage condition. |

**Matrix checkpoint.** Use the 20 reductions of `Paper.Reuse.cell`. Initial composition comes from IV. Addition on existing slots uses the extension and reconstruction arguments. Core replacement retains a qualifying family and requires the new core's own security and closures. Predicate replacement checks the retained system and the new occurrence. Removal can project eligible honest observations. Knowledge and issuance after removal require qualification of the surviving family. Preserve the original guards on request changes, new slots and final binding clients. The three supporting examples in VI.D are grouped separately under `sec:reuse-limits`.

**Stop for review after VI.** Check all conjuncts in the existing matrix and the stated direction of every observation comparison before starting V.

## V · Shared logical oracle

| Target and paper lines | First sources to examine in 40fe5d30 | Work required by the candidate |
|---|---|---|
| `Th.ordered` · 41–50 | `OrderedCompleteness.process_failure/finish_ok`, `OrderedPrivacy.process_tv` | Adapt the list argument to evolving state. Keep every refusal, prior reply, table update and final verification. Prove reliability independently of the optional simulation hypothesis. |
| `Th.replay` · 134–154 | `Position.positionLoss_le`, `Success.tableSuccess_of_round`, `Count.avg_cost_mult_le`, `FamilyTrial.marginal` | Check shuffle and stopping first. Preserve the original marginal and prehistory. Verify per-address contact, per-position compatibility, multiplicity, residual events and expected executions, including unsuccessful searches. |
| `Th.history` · 225–235 | `AdaptiveSession.adaptive/charge_expected`, `HeldReport.ledger_mean` | One public rule must work for all admitted couplings. Preserve the held credential and observer reads. Orient the weighted estimate to charge the real history. No reissuance or table reset. |
| `Th.multiuser` · 299–332 | `MultiExposure.exposure`, `MultiDelay.deferred`, `MultiComparison.comparison`, `MultiHistory.history`, `MultiLimits.limits` | Replace the compiled tree argument with depth-indexed execution. Distinguish eager display charges from the corruption cost. Check successful rows in order with duplicates, and the call cap even at halt. Derive the real table cover only under growth. Keep the supplemental draw and its extra call separate. |

**First V decision.** The old pool sampler does not directly discharge [the candidate search](../../CredProofs/Model/Partners.lean). A role tests the alternatives in a uniform order without replacement. The first locally accepting rerun at the required position stops the search even if the answer is incompatible. The old first-acceptance and call-count proofs are comparison material until both facts are established for that search. Include exhaustion and an empty alternative list. Keep the centre execution in the cost. If the required law or bounds need a stronger premise, report the exact missing premise and stop that route.

## Execution rules after approval

1. Reconcile this list against the R3 verdict and the owner's frozen hashes. Assign proof authors distinct from the statement author and reviewers. No statement edits by proof authors.
2. Start from the paper claims. Port only needed results. P1 `Lemmas/` can use L0. P2 `Theory/` can use L0–L2, generic paper statements and P1. Neither imports the historical library. Scheme proofs and concrete registry entries stay outside R4.
3. For each actual port, record the final name and destination line, source revision, file, line, digest and changes in the active register. Recheck all dependencies, trust conditions and exact statement types at each checkpoint. A missing premise goes back for a statement decision. No checks have been relaxed.

**Checks completed for this plan.** Source file hashes match the old manifest. All 114 source names and lines resolve by source inspection. The old claims index also identifies 40 of those declarations. All 61 proposed statement locations and the named registry reservations were checked against Checkpoint A. Every matrix conjunct resolves to a listed statement. These are inventory checks only. R3 and the subsequent freeze decision are pending.
