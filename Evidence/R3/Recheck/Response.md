# R3 recheck · G1–G8

**Ready for independent review.** Parent `5406e4f5b9b457d64fed9016317768d41de095f5` on `clean-build`. The paper stays at `7b11d99243130e4bed22da44c339080318241b19`. The manuscript, previous editions and submission pin are unchanged. This revision proposes statements and checks their instances. Approval to freeze and the general proofs are separate steps.

The [source delta](DeclarationDelta.tsv) hashes declaration blocks relative to that parent. It records 14 changed, six added and three removed blocks. A declaration using a changed definition may have changed meaning even if its own text stayed the same. In the paper modules the changes are one named result, three supporting results and one deleted supporting result. See the [generic review](rereview-A.md), [concrete review](rereview-C.md) and [current index](../../Statements.tsv).

## Decisions for the reviewer

| Item | Change and scope |
|---|---|
| G1 | [Provider](../../../CredProofs/Schemes/Provider.lean) lines 15–34 index the registration by signature and auxiliary types. Lines 66–75 use the actual issuer at the sampled key. [Installation.issue](../../../CredProofs/Schemes/Accounting.lean) line 84 signs exactly the logged values after admission. The interpreter replaces the base service's signing field in both branches. The controller cannot choose what the signing oracle returns. |
| G2 | [PS](../../../Audit/Sanity/Attribution.lean) line 195 and [BBS, keyed and multiple](../../../Audit/Sanity/RowChecks.lean) lines 38, 80 and 89 instantiate every antecedent of `Prop.afterShows` together for each profile. The [R5 register](../../Obligations.tsv) U29–U33 separately requires the BLS installations and supported draws at applications 189 and 249 and recovery 269, 324 and 344. |
| G3 | Removed `Layout.eligible`. [Appendix C.A](../../../CredProofs/Paper/Concrete/AppendixB.lean) retains only `Layout.intervals`. Presentation support, row exclusion and the quantitative bound for the five-coordinate illustration are deferred. |
| G4 | [Native.dateView](../../../CredProofs/Paper/Concrete/Native.lean) line 44 requires distinct tags and the range and weight hypotheses. It concludes the two addresses differ, both reconstruct from their respective responses and both native checks pass. Only equal decoded challenges imply agreement of the untagged transcripts in this statement. The common inputs and tape are explicit. It does not assert equality of issuer-specific digests or success of an entire wallet. |
| G5 | [EditRule](../../../CredProofs/Paper/Generic/Edits.lean) lines 97 and 111 quantify only over the final budget. The family blocks, core, binding and permitted programs must all qualify there. No argument about class growth is used. |
| G6 | [Prop.afterShows](../../../CredProofs/Paper/Concrete/Attribution.lean) line 13 permits any law on the registered nonzero keys. A point mass gives the fixed-key instance. The strategy and public maps are fixed before sampling. The uniform laws still specialize this one statement. |
| G7 | The scalar parameter satisfies `r = x.registration.order`. [Provider.order](../../../CredProofs/Schemes/Provider.lean) line 49 computes the cardinality of the signer's field in each constructor. The word and nonce cardinalities stay independent. |
| G8 | The [appendix proposal](../../PaperProposals/concrete-algorithms.tex) identifies the admission and release checks that use nonzero scalars. The holder secret is now hᵤ, the published point is Pᵤ, and v counts pre-challenge verification calls. OVerify uses the keyed final-verifier test and retains all four reads on rejection. No manuscript edit. |

## Signing and sampling

* PS returns the two group elements from `PS.issue` with uniform nonzero signing coins. BBS and keyed issuance return a point and a field element or a refusal. Both keyed profiles use `Keyed.issue` on the parsed point and six values. The scorer uses the same keys, signing bases and parsers.
* The BBS public domain is a total function on the public image. For `Issuers.linkedSample` the optional domain is the same function followed by `some`. [Provider.supplied and Provider.auxiliary](../../../CredProofs/Schemes/Provider.lean) use the same `BBS.supply`, message base, field law and issuer. The exact `Auxiliary.report` call converts the private response to the linked pair. The provider alone keeps the extra row. The strategy gets neither that signature nor a corresponding entitlement. The row encoder must round-trip on the sampler support.
* [Installation.shows](../../../CredProofs/Schemes/Installation.lean) checks splitting against these actual signing laws. BBS reserves two field atoms for refusal in the public coin. Keyed registration uses the same `Keyed.readyCoin` and `Keyed.issue` as `Issuers.registeredCoin`. That result concerns the readiness marginal for a supported enrollment. The conditional successful-signature law, admission and the correspondence of the real enrollment process still have to be established for each application.
* The [finite examples](../../../Audit/Sanity/README.md) use point masses and actual direct signing. [RowCoins](../../../Audit/Sanity/RowCoins.lean) checks the conditional laws and costs. The two keyed examples use distinct nonzero bases in a binary vector space. The three additional games submit a signing-success bit and test the corresponding same-row explanation. They exercise both signer outcomes. Their controllers do not ask for a display. Their notices are constant and preserve the table. The separate [multiple-credential checks](../../../Audit/Sanity/MultipleTest.lean) exercise registration, repeated release, verification and rejected reads. These tests do not discharge the real six-message or BLS obligations.

## Reason for the BBS guards

The reference at `40fe5d30` is read only. In `Lib/DeviceBinding/BbsVectorPrivacy.lean` lines 44–50, the issued witness requires a nonzero exponent. `BbsDateBlind.lean` lines 41–45 use it when re-establishing admission with new openings. `BbsDrawSigner.lean` lines 39–55 exclude the zero atom separately from the pole. The release predicate at `BbsVectorPrivacy.lean` lines 137–141 and scalar readback at `AcceptedPresentation.lean` lines 333–358 and 431–444 require a nonzero credential challenge and responses. Applying the same release test after the query preserves the rejection signal and retained reply. These are restrictions of the reused profile. Neither is required by the pairing identity alone. No wire correspondence is inferred.

## Validation

The [input manifest](ValidationInputs.sha256) has SHA-256 `6d97d88a78503c98e284f07581a5b0a62c3546979cb28c443ffb5c9e915106d3`. All 141 source, configuration, register and check inputs matched the validation copy. The [receipts](../../Checks.tsv) identify the final runs. [Development log hashes](DevelopmentRuns.tsv) include earlier type, tactic and linter errors on working copies. Lake used the existing pinned dependencies. The library's trust check, toolchain, replay mode and compiler settings match the parent.

| Run | Outcome |
|---|---|
| R360 | Build, 82 individual module replays and the fresh whole-library replay passed in 364 seconds combined. |
| R361 | All 390 stored declarations in 26 test modules passed the axiom audit, plus 25 finite checks. The index covers 105 positive cases, 16 primary premise drops and the separate singleton exercise. |
| R362 | 82 modules, 2,629 compiled declarations, 18,595 first-party references, 247 reachable scheme inputs, 13 package pins and 288 provenance rows. All 17 named and 88 supporting propositions, 21 interfaces and 20 reduced matrix cases passed the statement checks. |

The only permitted axioms remain `propext`, `Classical.choice` and `Quot.sound`. The [previous report](../Response.md) records the historical controls. No constructor settings changed. The recheck keeps [all 97 source labels](../../Labels.tsv) and the existing 79 in-scope destinations. The planning branch for R4 remains separate.
