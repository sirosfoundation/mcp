# Reading the proofs alongside the draft

This guide follows draft `3951da401b877e8fd95005a17729a37723a71acd`. The paper cites the original proof edition `40fe5d30f05f304a9a5926b826bfc3337ccf9577`. The development edition keeps those references and adds a second route through the specification. The [earlier paper map](../PAPER-MAP.md) follows an older outline.

**Start with a change.** If the credential core changes, its provider proves authentication for the new core. The predicate provider can keep a certificate within its stated domain. The installation checks which signed values enter the predicates, that openings agree and that the actual proof clients are covered. An old presentation that happens to accept every honest input does not establish any of these adversarial guarantees.

## Find a result

From the repository root, no Lean installation is needed for these lookups.

```sh
python3 Guide/find.py --cell replaceCore privacy
python3 Guide/find.py --cell remove knowledge
python3 Guide/find.py --section VII qualified
python3 Guide/find.py applications.tex:50
```

A cell lookup prints the original theorem, registered reference, current endpoint, allowance, conditions and one generic step reached through its proof body. The last two commands follow **the draft's actual links** into the original sources. Use `--section` for IV through VIII or A through E. For I to III, IX and X use the reading paths below. The reference check resolves locations and declaration names. Assessing a prose claim still requires reading the assumptions.

## I–III · Model and provider obligations

Read [the checklist](../Evidence/Architecture/Assumptions.md), then [the policy guide](../Spec/README.md), [the games](../Spec/Foundations/Games.lean), [credential](../Spec/Credential/Core.lean), [family](../Spec/Predicate/Family.lean) and [presentation](../Spec/Presentation/Algorithms.lean). A singleton is a family. A family can qualify through its members or under a [direct joint game](../Spec/Predicate/Joint.lean). A joint certificate need not cover a selected subset.

* **Core.** Check one authenticated message vector, disclosures and openings to the selected commitments. DATE decides its own interval condition.
* **Family.** Check the ordered signed positions, public input and the actual opening relation. A position may occur in multiple predicates. An individual predicate selection is injective.
* **Installation.** Supply the exact statement conversions and eligible programs for the requested property. A public reader can use the permitted prover tape. Receipt of that tape gives no general right to an issuer secret or private log.

The [provider translation](../Bridges/Composition/ProviderLaws.lean) gives both directions where the statement map has a right inverse and the policy is the specified lowered policy. [The review checklist](Review.md) states the direction of each principal translation. [The conformance examples](../Vectors/README.md) show how the two index spaces work.

## IV · Composition with independent setup

The [assembly endpoint](../Bridges/Composition/Endpoints.lean) exposes `Selection.assembleGeneric`. The credential and selected roles are charged once per occurrence. Endpoints for a particular property can use smaller sets of hypotheses than the combined theorem.

| Draft anchor | Generic proof | Concrete obligation |
|---|---|---|
| IV.A · `th:complete` | [Staged failure, perfect and bounded cases](../Proofs/Composition/Completeness.lean) | The staged lemma allows preparation failure. The [installed typed sampler](../Bridges/Composition/Honest.lean) prepares values without an abort. |
| IV.B · `th:knowledge` | [Readers and one tested conflict](../Proofs/Composition/Readers.lean) | [Alignment](../Bridges/Composition/Reading.lean) ties all local scores and the binding report to the same submission. [Eligibility](../Bridges/Composition/Clients.lean) covers the actual public clients. |
| IV.C · `th:issue` | [Issuance](../Proofs/Composition/Readers.lean) | The [issued route](../Bridges/Composition/Knowledge.lean) needs its own eligible clients, prefix and signing cap. Recover one successful row including the matching vector. A valid authentication for that vector need not equal the signature bytes issued. |
| IV.D · `th:direct-privacy` | [Privacy](../Proofs/Composition/Privacy.lean) and [joint honest views](../Spec/Composition/Honest.lean) | Fix a true input before setup. Keep public parameters and component outputs in view. Check the [actual sampling order](../Proofs/Composition/Views.lean), public hiding and the role simulations on supported inputs. |
| IV.E · `lem:rebuild` | [Rebuild from the retained observation](../Proofs/Reuse/Restoration.lean) | [Predicate insertion](../Bridges/Reuse/Predicate.lean) uses existing commitments. The reconstruction kernel sees only the retained public view. |

For a joint honest family guarantee, the law to cover is the one in `Family.view`. [The member route](../Proofs/Composition/Family.lean) proves sufficient conditions for this law. The assembly specialized to early issuance assumes the signing phase is independent of proof setup. A predicate added on new commitment slots needs further justification.

## V · Shared logical random oracle

The shared-oracle experiments have separate state and cost arguments. Follow [ordered execution](../Lib/Socket/Credential/OrderedJoint.lean), [pair replay](../Lib/Socket/Credential/PairReplayContract.lean), [held observations](../Lib/Socket/Credential/HeldReport.lean) and [service access](../Lib/Socket/Credential/MultiService.lean) for `th:ordered`, `th:replay`, `th:history` and `th:multiuser`. Retaining a prior response, a failed display or a query can affect later experiments. Equivalence of one verifier decision alone supplies no equality of observations.

## VI · Which argument survives an edit?

Each entry below is a sufficient route for one fresh typed presentation under independent setup. The [cell guide](Reuse.md) pairs each generic bound calculation with the decisive installation lemmas or provider premises. Column headers link to the combined endpoints. See the [allowances and conditions](../Evidence/Architecture/Assumptions.md) and [checked routes](../Evidence/Composition/Matrix.tsv).

| Property | [Compose](../Bridges/Composition/Endpoints.lean) | [Add predicate](../Bridges/Reuse/Endpoints.lean) | [Replace core](../Bridges/Reuse/Endpoints.lean) | [Replace predicate](../Bridges/Reuse/Endpoints.lean) | [Remove predicate](../Bridges/Reuse/Endpoints.lean) |
|---|---|---|---|---|---|
| Completeness | Core and family | Earlier success then new check | Retained rejection plus new core | Project then add | Project |
| Knowledge | Readers and one comparison | Retained openings plus new reader | Family and new core | Retained openings plus new reader | Qualify the retained system again |
| Issuance attribution | Issued clients and actual forger | Same row plus new reader | Same family, new issuer proof | Same row plus new reader | Check the retained reader on the issuance prefix |
| Privacy | Core, family and public hiding | Restore added part | Compare retained laws, restore core | Project then restore | Project |

**Removal and knowledge.** [The proof](Reuse.md#remove-a-predicate) starts with a reader qualified for the remaining predicates and core. It only discards openings from the reader's output. Knowledge for the larger system cannot supply that qualification on its own.

For VI.C, [failureAlone and privacyAlone](../Bridges/Reuse/Core.lean) expose **separate** conclusions. For each valid new input supply a valid old counterpart for the same request. The earlier witness is for the comparison only. The failure bound pays old failure, the change in the real retained view and new core failure. The privacy bound pays old privacy, the changes in the real and simulated projections, and new core privacy. No previous authentication proof licenses a new one. The [partial projection lemma](../Lib/Socket/Credential/OptionalTransfer.lean) covers a separate case with optional output.

For VI.D, [OpeningBit](../Lib/Socket/Credential/OpeningBit.lean) separates local simulation at fixed witnesses from randomizing an opening in a whole view. [HiddenFlag](../Lib/Socket/Credential/HiddenFlag.lean) shows why simply dropping coverage can invalidate a proposed inference. Neither is a failure of a qualified DATE reader.

## VII · Concrete installations

1. **One shared reader.** Start with [DatePm.qualified](../Lib/DeviceBinding/DatePmFamily.lean#L47). The [BBS](../Lib/DeviceBinding/BbsFamilyRecovery.lean#L71), [PS](../Lib/DeviceBinding/PSFamilyRecovery.lean#L66) and [typed keyed BBS#](../Lib/DeviceBinding/SharpPmRecovery.lean#L66) applications require compatible evidence for the original submission. The primary profile uses distinct attributes. The [overlap and permutation examples](../Applications/Vectors/Fixtures.lean) have their own slot maps.
2. **Different experiments.** Compare [three application adapters](../Bridges/ApplicationCorrespondence/OriginalTypes.lean). The shared result interprets predicate evidence. Each application supplies its own authentication, replay, issuer policy, context and exceptional cases. The typed keyed extension requires the holder and vector in the same row.
3. **Held credentials.** [DATE](../Lib/DeviceBinding/DateHeldFinite.lean) and [DATE plus pseudonym](../Lib/DeviceBinding/TripleHeldFinite.lean) transfer the privacy comparison to a held PS credential. The issuer-linked BBS pair belongs to the auxiliary proof. Keep the actual persistent PS table, observer calls and stops in the experiment.
4. **Entitlement.** The [sampled-issuer](../Attribution), [holder](../Holders) and [verification](../Verify) results distinguish a matching entitled issuance from an honest-only display. The pre-challenge verification version gives its reporter the specified extra access. Check the corresponding provider hypothesis.

## VIII–X and appendices

* VIII and Appendix E concern [the original audit](../Evidence/README.md). [Additional evidence](../Evidence/Composition/README.md) covers the local development work separately. The counts in the draft refer to its frozen edition.
* Appendix A starts at [typed statements](../Lib/Socket/Credential/TypedStatements.lean) and [family assembly](../Lib/Socket/Credential/MatrixFamilyUnion.lean). Appendix B gives core details including the [typed keyed protocol](../Lib/DeviceBinding/SharpVecProtocol.lean).
* Appendix C includes the [interval example](../Lib/DeviceBinding/SharpEligibilityRanges.lean) and issuance and recovery costs. Appendix D includes [comparison of real projections](../Lib/Socket/Credential/TypedPluginSharp.lean) and [privacy transfer](../Lib/Socket/Credential/TypedPrivacyTransfer.lean).
* IX and X discuss related work and conclusions. The mechanical checks cover Lean declarations and their dependencies. Reading a statement still requires distinguishing fixed inputs from adaptive choices and typed logical calls from concrete byte encodings.
