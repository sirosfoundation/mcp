# Which parts of a credential proof can be reused?

18 December 2026 · Local proof revision `0ee52c098ccfd117db717400ea5eb8f9a13d7adb` · [Progress](BBS-SHARP-PROGRESS.md)

**Reuse the DATE proof at its stated interface.** Each installation must show that its credential reader opens the commitment at the intended signed coordinate and supplies the corresponding statement to DATE. It must also justify the applicable challenge, setup and issuer assumptions. The three systems authenticate credentials differently. The public choice of system remains visible.

The common paper sources are frozen at `bfb3cf2369f4b4e37ae2fc230ee58f76f4162219`. The vector BBS# baseline is `1c2fc40c96e7cf13801bb1e5dbec12d12aea2353`. All 19 Lean and two ACL2 links from the earlier freeze still resolve to byte-identical files. Its one-attribute example, [conditional keyed recovery](device-binding/DeviceBinding/SharpDateJoint.lean#L32), has a narrower scope than the later vector results.

## RQ1 · From a credential to an eligible record

| Check | What Lean establishes | What the installation must supply |
| --- | --- | --- |
| S1 · [Selected opening](device-binding/DeviceBinding/SharpSharedDate.lean#L70) | For an authenticated return, the two ordered lookups identify the signed value and its actual blinder. The [native DATE reader](device-binding/DeviceBinding/SharpSharedDate.lean#L37) either agrees on both and proves the inclusive range, or supplies a tested nontrivial Pedersen relation. The [outcome](device-binding/DeviceBinding/SharpSharedDate.lean#L60) retains core exceptions. | Bound issuer and domain, correctly wired commitment, nonzero blinding generator and compatible pairs for the retained packet. The [BBS](device-binding/DeviceBinding/SharpSharedInstall.lean#L33), [PS](device-binding/DeviceBinding/SharpSharedInstall.lean#L55) and [BBS#](device-binding/DeviceBinding/SharpSharedInstall.lean#L77) applications each discharge authentication with their own reader. This deterministic statement requires no log. |
| S2 · [One six-message record](device-binding/DeviceBinding/SharpSixJoint.lean#L78) | For every 32-byte nonce, the same admitted record has a successful path in each of the three experiments. Disclose position 0, commit in order [1,2], read slot 0 at signed position 1. Position 1 equals 1, position 2 differs. The [common interval](device-binding/DeviceBinding/SharpSixProfile.lean#L73) is [0,40176]. Indices start at zero. | Provisioned parameters, the stated pairing and base, an actual issuer and, for BBS#, the holder. Each [issuer context](device-binding/DeviceBinding/SharpSixProfile.lean#L65) feeds its own digest. These are separate support statements under the respective sampling laws. |
| S2 · [Local inputs](device-binding/DeviceBinding/SharpSixCalls.lean#L54) | The [three native checks](device-binding/DeviceBinding/SharpSixCalls.lean#L69) pass at their own replies for the common in-range value. The [returned DATE views](device-binding/DeviceBinding/SharpSixCompare.lean#L49) agree for matched openings, tape, digests and replies. The tags still differ. | [Successful BBS play](device-binding/DeviceBinding/SharpSharedCall.lean#L37), PS and keyed post-guard constructors. The comparison neither predicts release nor equates complete packets. The actual success paths and probabilities are in [Rates](device-binding/DeviceBinding/SharpSixJoint.lean#L66) and [three](device-binding/DeviceBinding/SharpSixJoint.lean#L78). |
| S3 · [Fixed issuance](device-binding/DeviceBinding/SharpEligibilityRanges.lean#L59) | In the five-attribute example, the policy admits 0 to 3 at position 3. Changing the DATE request leaves each [successful signed entry](device-binding/DeviceBinding/SharpEligibilityRanges.lean#L104) intact. For each matching request, [a fresh preparation can pass](device-binding/DeviceBinding/SharpEligibilityShows.lean#L29). | Two separate one-show requests. Slot 1 selects position 3. The example uses identity encoding and illustrative generators. It supplies no hardness estimate. |

| S3 request | Issued value 1 | Issued value 2 |
| --- | --- | --- |
| [0,1] | Eligible | Cannot explain |
| [2,3] | Cannot explain | Eligible |

The [actual return](device-binding/DeviceBinding/SharpEligibilityExcluded.lean#L31) identifies the value and blinder at position 3 and slot 1. An [ineligible row](device-binding/DeviceBinding/SharpEligibilityExcluded.lean#L47) cannot be the explanation, including in a mixed log. Another eligible row may explain the presentation. [Tested alternatives](device-binding/DeviceBinding/SharpEligibilityExcluded.lean#L85) remain possible. The [probability bound](device-binding/DeviceBinding/SharpEligibilityBound.lean#L47) is for the joint event of acceptance and no qualifying successful row, including the [wrong singleton](device-binding/DeviceBinding/SharpEligibilityBound.lean#L59) case. It uses the full BBS# allowance below. It makes no claim about acceptance conditioned on a particular log.

## K1–K8 · The concrete DATE applications

The columns describe the specified typed logical-oracle applications. BBS uses the draft-15 equation. BBS# denotes the typed keyed extension. The data do not establish wire interoperability or security of a deployed hash. Let r be the scalar field order.

| Obligation | BBS · public | PS · public | BBS# · keyed |
| --- | --- | --- | --- |
| K1 Authentication | [Configured key, domain and BBS equations](device-binding/DeviceBinding/SharpSharedInstall.lean#L33), with the pairing condition and exceptional branches. | [Issuer-dependent public key](device-binding/DeviceBinding/SharpSharedInstall.lean#L55) and PS signature on the vector. | [Validity and holder pairs](socket/Socket/Credential/SharpVecReader.lean#L20) yield a holder scalar and authenticated full vector or tested exception. The issuer secret stays in [keyed verification](device-binding/DeviceBinding/SharpVecProtocol.lean#L65). |
| K2 Disclosure | [Raw disclosures](device-binding/DeviceBinding/DateAttribution.lean#L169) must match one scanned record. | [Ordered public values](device-binding/DeviceBinding/DateAttribution.lean#L125) and one successful record. | [Disjoint ordered positions](device-binding/DeviceBinding/SharpVecPositionChecks.lean#L20) and [encoded display](device-binding/DeviceBinding/SharpVecDisclosure.lean#L25). [Raw ambiguity](device-binding/DeviceBinding/SharpVecDisclosure.lean#L73) needs a charge or [injectivity on admitted inputs](device-binding/DeviceBinding/SharpVecDisclosure.lean#L81). |
| K3 Linkage | [BBS reader](device-binding/DeviceBinding/SharpSharedInstall.lean#L33) supplies the selected opening. | [PS reader](device-binding/DeviceBinding/SharpSharedInstall.lean#L55) uses its own position map. | [Keyed reader](device-binding/DeviceBinding/SharpSharedInstall.lean#L77) uses the vector layout. [The native DATE check and reader](device-binding/DeviceBinding/SharpVecNativeDate.lean#L51) agree on matched local inputs. |
| K4 Recovery | [Two roles](device-binding/DeviceBinding/DateAttribution.lean#L169), expected complete runs ≤ q₂+3. | [Two roles](device-binding/DeviceBinding/DateAttribution.lean#L125), expected complete runs ≤ q₂+3. | [Three roles](device-binding/DeviceBinding/SharpVecSampleRecovery.lean#L58), expected complete runs ≤ q₂+7. [Capped version](device-binding/DeviceBinding/SharpVecReplayBudget.lean#L126) uses ≤ t+1 and pays one tail. |
| K5 Honest execution | [Six-message failure](device-binding/DeviceBinding/SharpSixJoint.lean#L66) ≤ 2⁻²⁵⁰ including signing refusal 2/r. [Earlier cells](device-binding/DeviceBinding/HonestPairLive.lean#L51) add the stated cover charge. | [Six-message acceptance](device-binding/DeviceBinding/SharpSixJoint.lean#L78) 1 for every tape. [Prior replies](device-binding/DeviceBinding/HonestPairLive.lean#L98) are retained. | [Issuance and show](device-binding/DeviceBinding/SharpVecExact.lean#L68) succeed with probability (1−1/r)^(N+2) for N commitments under admission. At N=2 that is (1−1/r)⁴, including refusal 1/r. [Guard aborts](device-binding/DeviceBinding/SharpEligibilityShows.lean#L76) are separate. |
| K6 Privacy | [Direct bound](device-binding/DeviceBinding/TaggedDateLive.lean#L30) m/r with a consistent issuer-linked pair. | [Direct bound](device-binding/DeviceBinding/TaggedDateLive.lean#L55) m/r using public inputs. [Transfer bound](device-binding/DeviceBinding/DatePrivacyTransfer.lean#L61) m/r + 2⁻²⁵⁰. | [Matched real choices](device-binding/DeviceBinding/SharpVecPrior.lean#L59) have identical one-show laws. [Empty-table simulation](device-binding/DeviceBinding/SharpVecObservation.lean#L98) and [covered simulation](device-binding/DeviceBinding/SharpVecRegisteredPrivacy.lean#L87) have different costs. |
| K7 Request | [Public digest test](device-binding/DeviceBinding/DateRecomputedRecovery.lean#L99) uses the BBS context, original nonce and commitments. | [The sampled issuer](device-binding/DeviceBinding/DateSelectedClient.lean#L89) determines the rebuilt PS context. | [Both credential addresses](device-binding/DeviceBinding/SharpVecPositionChecks.lean#L34) determine the front. DATE keeps its own payload. |
| K8 Attribution | [BBS signing game](device-binding/DeviceBinding/DateAttribution.lean#L169), successful row and exact reader returns. | [Fresh PS signing](device-binding/DeviceBinding/DateSelectedClient.lean#L119) and retained original. | [Full encoded vector](device-binding/DeviceBinding/SharpVecPositionChecks.lean#L76) and holder point on one row under [sampled-key recovery](device-binding/DeviceBinding/SharpVecSampleRecovery.lean#L58), with the [four provider tests](device-binding/DeviceBinding/SharpVecScores.lean#L67) below. |

### Events, budgets and unresolved terms

The retained games preserve the unconditional original law, including the sampled issuer, successful pre-nonce log, nonce, packet and verifier responses in the respective models. The bad event combines acceptance with failure to recover a qualifying witness for **that original**. The reader needs replay access. It cannot infer a witness from the public transcript alone. The following bounds use each client's own pre- and post-nonce query budgets q₁ and q₂, signing cap s, nonce space size n and λ = `BbsDate.ell / |FieldWord|`. The signing budget applies to each issuer reduction. Execution counts concern complete post-nonce runs.

| Game | Upper bound on joint failure | Expected runs |
| --- | --- | --- |
| [BBS](device-binding/DeviceBinding/DateAttribution.lean#L169) or [PS](device-binding/DeviceBinding/DateAttribution.lean#L125) with DATE | 2q₁/n + (q₂+2)λ + the installation's `onlineScans` | q₂+3 |
| [BBS](device-binding/DeviceBinding/TripleAttribution.lean#L206) or [PS](device-binding/DeviceBinding/TripleAttribution.lean#L151) with DATE and polynomial pseudonym | 3q₁/n + (q₂+3)λ + its own `onlineScans` | q₂+4 |
| [Keyed BBS# with DATE](device-binding/DeviceBinding/SharpVecSampleRecovery.lean#L58) | q₁/n + (q₂+6)λ + four scores | q₂+7 |

* The first two rows use injective nonce encoding, compatible special-soundness hypotheses and the given issuer games. The scan sum retains authentication forgery, core failure, Pedersen binding, raw encoding collision and plugin scores as defined for that installation. In the triple, shared positions use the same value and blinder, in the polynomial's specified order.
* The [four BBS# scores](device-binding/DeviceBinding/SharpEligibilityBound.lean#L40) check a valid authentication and holder scalar for an unlogged holder-point/vector pair, a scalar for the issuer key, a zero numerator with its evidence, or a Pedersen relation. An unlogged pair need not yield a fresh combined point. The provider must justify the game including its enrollment rules and exceptional cases. A cutoff adds `Replay.surcharge` once and uses the stopped clients. [Recovery](device-binding/DeviceBinding/SharpVecSampleRecovery.lean#L58) separately bounds acceptance without any supporting row.
* The statements neither identify a recovered authenticator with the exact bytes issued nor give a total running time. The statistical terms do not discharge the reduction advantages.

## RQ2 · Reuse and its limits

| Model | Result and inputs | Observation and price |
| --- | --- | --- |
| Independent local setup | [Typed statement](socket/Socket/Credential/TypedStatements.lean#L27), [composition](socket/Socket/Credential/TypedGuarantees.lean#L84) under local laws, program closure, public hiding and binding. | Perfect completeness, chosen-statement knowledge error ≤ ε₀ + Σ εᵢ + β, fixed-input joint simulation error ≤ δ₀ + Σ δᵢ. Setup and proofs remain visible. |
| Independent issuance and extension | [Ordinary issuance](socket/Socket/Credential/TypedPublicComposition.lean#L93) uses a signing prefix independent of proof setup, eligible projected readers and a bound of s calls. [Addition](socket/Socket/Credential/PluginExtension.lean#L142) uses a previous successful scan, domain guard, wiring and actual extra return. | Logged failure ≤ α + Σ ηᵢ + β + the derived forger's advantage. Addition preserves one record and [overlap](socket/Socket/Credential/PluginExtension.lean#L168), or gives a tested failure. The added relation requires its own evidence. |
| Independent replacement | [Coverage](socket/Socket/Credential/TypedPrivacyReuse.lean#L73) needs an old authenticated counterpart for every true new input, matching all disclosed and committed values. [General transfer](socket/Socket/Credential/TypedPrivacyTransfer.lean#L71) can instead charge changes to both predicate projections. | Under the common simulator and coverage, new error ≤ earlier whole error + new core error. [Opening bit](socket/Socket/Credential/OpeningBit.lean#L132) separates joint from local simulation. [Hidden flag](socket/Socket/Credential/HiddenFlag.lean#L190) shows that omitting coverage can break the implication. Both are finite examples. |
| Ordered logical queries | [Joint view](socket/Socket/Credential/OrderedJoint.lean#L95), [tagged composition](socket/Socket/Credential/OrderedTags.lean#L85), [repeated ledger](socket/Socket/Credential/OrderedLedger.lean#L84) under per-call hypotheses on the reached histories. | Keep preparation, failed attempts, verification and the evolving table. History error is at most the expected sum of the local charges on the specified paths. [Refusal regression](socket/Socket/Credential/OrderedRetryLaw.lean#L63) shows how an old response can persist. |
| Mixed challenges | [Recovery](socket/Socket/Credential/MixedReplayContract.lean#L75) and [installation](socket/Socket/Credential/MixedInstallation.lean#L32) require the applicable local proofs, nonce fibres and budget bounds. | For each common public test, unsupported acceptance ≤ failed recovery ≤ `Mixed.loss`. The bound uses the layout's multiplicities and incompatibility rates. It does not impose a new cost on other trees. |

### Two routes to one-show privacy on a tagged logical oracle

Let m bound an applicable cover of earlier occupied addresses across possible preparations. The simulator preserves the permitted public statement, issuer data, disclosures, nonce when reached, observable refusal or abort, verifier outcome and final cache as defined by each view. The triple also keeps the scoped pseudonym. The target PS simulator receives public data. The BBS source simulation uses a valid auxiliary pair (U, x·U) with U nonzero.

* **Direct proofs.** [BBS with DATE](device-binding/DeviceBinding/TaggedDateLive.lean#L30) and [PS with DATE](device-binding/DeviceBinding/TaggedDateLive.lean#L55) each cost at most m/r, hence zero from empty. In the overlapping triple, [BBS](device-binding/DeviceBinding/TriplePrivacy.lean#L47) and [PS](device-binding/DeviceBinding/TriplePrivacy.lean#L83) have that price at the stated wallet inputs. The separate issuance checks retain the BBS refusal and guard terms plus the [PM mask allowance](device-binding/DeviceBinding/TripleIssuance.lean#L54), and [PS failure](device-binding/DeviceBinding/TripleIssuance.lean#L95) ≤ 1/r.
* **Transfer.** [DATE](device-binding/DeviceBinding/DatePrivacyTransfer.lean#L61) and [DATE with the overlapping pseudonym](device-binding/DeviceBinding/TripleSwapTransfer.lean#L65) each yield PS simulation error ≤ m/r + 2⁻²⁵⁰. The [two-real PS comparison](device-binding/DeviceBinding/TripleSwapComparison.lean#L52) for the triple has the same price at matched disclosures and pseudonym. [DATE pricing](device-binding/DeviceBinding/DatePrivacyTransfer.lean#L38) and [triple pricing](device-binding/DeviceBinding/TripleSwapTransfer.lean#L37) separate the earlier bound and missing-output charge. This route rebuilds the target context and accounts for occupied cells. The arithmetic bound can be looser than a direct proof.
* **Keyed application.** [Two actual signing requests and one presentation](device-binding/DeviceBinding/SharpVecRegisteredShow.lean#L48) preserve the choice law for eligible matched inputs. [Visible markers](device-binding/DeviceBinding/SharpVecRegisteredMarkers.lean#L32) are the count and first-match bit. The replay siblings stay private. [Empty simulation](device-binding/DeviceBinding/SharpVecRegisteredPrivacy.lean#L59) is exact. With a cover of b possible prior **reply words**, the [timeout distance](device-binding/DeviceBinding/SharpVecRegisteredPrivacy.lean#L87) at t trials is the expectation over registered keys of (1−1/r)² · (1−(b+1)⁻³)ᵗ. This cover counts words, unlike m above. The keyed result establishes neither repeated-show security nor a public authenticator.

### D1 · What the proof terms actually use

The [BBS](device-binding/DeviceBinding/SharpSharedInstall.lean#L33), [PS](device-binding/DeviceBinding/SharpSharedInstall.lean#L55) and [keyed](device-binding/DeviceBinding/SharpSharedInstall.lean#L77) installations all reach [the same selected-coordinate lemma](device-binding/DeviceBinding/SharpSharedDate.lean#L70) and native DATE soundness. Only the matching core's tested authentication lemmas occur in each of those three dependency sets. The helper named `SharpVec.Keyed.reader_cases` works from the local DATE pair.

Both `fromBbs` proofs reach `PS.fresh_query` and earlier whole BBS privacy. Neither reaches the tested direct whole-PS privacy results. Stopping expansion at [Six.bPrivate](device-binding/DeviceBinding/DateBbsObserved.lean#L83) gives 1,612 declarations versus 1,670 uncut. Stopping at [TripleProfile.bObserved](device-binding/DeviceBinding/TripleObserved.lean#L43) gives 2,085 versus 2,198. The DATE simulation law enters through the earlier BBS branch. Triple transfer still reaches native soundness fields through its installed ports.

In contrast, [Six.joint](device-binding/DeviceBinding/DateSelectedSix.lean#L61) reaches [direct PS simulation](device-binding/DeviceBinding/DateSelectedView.lean#L158). The new [three-core example](device-binding/DeviceBinding/SharpSixJoint.lean#L78) calls that conjunction and inherits this dependency. Cite the dedicated transfer results for reuse. A syntactic dependency can enter through a type or record field. These tests establish non-use of specified declarations. Several general arithmetic, cache and layout lemmas are shared across packages.

## E1 · How to check the evidence

This is incremental evidence from the producing team, using Lean 4.36.0 on 9950-proof. The branch is local. The proof commit adds 17 Lean modules, the changed aggregate imports and audit entries. The subsequent documentation commits change only this index and the progress table. Earlier checks are carried by source and receipt digest. ACL2 inputs match the common freeze. No ACL2 certification or equivalence proof was performed here.

In the accompanying archive, start at `receipts/vectorrq/`.

| Record | Coverage |
| --- | --- |
| `index/claims.tsv`, `index/logs/`, `index/freeze.tsv` | 108 declaration anchors with full names, source hashes and locations, revision and receipt line. 106 have individual entries. Two definitions, `Statement` and `Covered`, use the aggregate audit. The 21 freeze links are checked separately. |
| `strict/`, `integrated.log`, `DeltaAudit.lean` | All 17 additions passed individually with strict flags. The affected aggregate was rebuilt. The unchanged Socket aggregate was checked by digest. Transitive axiom checks cover all 419 new declarations, including 293 internal and 106 explicitly named entries. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. |
| `RQ/README.md`, `RQ/controls.tsv`, `index/readers.tsv` | 50 common roots plus 18 reused vector roots and five walks with a designated boundary. 1,142 name checks across those 73 walks. The separate `Check_TraceVRQ` walks cover 17 new roots and 3,108 distinct Socket or DeviceBinding declarations. |
| `modules.tsv`, `batches.tsv`, `audited-names.txt` | Cumulative BBS# evidence across 42 batches, 606 modules and 3,719 named checks including three separately checked definitions. These totals include earlier work. |

### Receipt verification

Run from the extracted archive. The Git bundle supplies the local branch including the proof revision. The following commands read the archived evidence without running Lean.

```sh
shasum -a 256 -c SHA256SUMS
r="$PWD/receipts/vectorrq"
git clone --branch codex/rq-strengthening-dec18 "$r/mcp.bundle" review
python3 "$r/index/verify.py" review
python3 "$r/index/readers.py" "$r" | cmp "$r/index/readers.tsv" -
(cd review && shasum -a 256 -c "$r/lean-tree.sha256" && shasum -a 256 -c "$r/acl2-tree.sha256")
(cd "$r/RQ" && shasum -a 256 -c SHA256SUMS)
```

### Optional Lean reproduction

In a fresh clone with the pinned toolchain and dependency cache available, the following commands build the two required imports and run the archived incremental audit from its own directory. These instructions are provided for review. The receipts above come from the capped incremental run.

```sh
cd review/etsi-ts-1194762/lean/device-binding
lake build +DeviceBinding +Socket.Proofs.All
lake env python3 - "$r" <<'PY'
import os, subprocess, sys
os.environ["LEAN_PATH"] = os.pathsep.join(
    os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep))
subprocess.run(["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                "-DwarningAsError=true", "DeltaAudit.lean"], cwd=sys.argv[1], check=True)
PY
```

The archive does not constitute independent reproduction. No provider signing-hardness result, concrete bit-security estimate, equivalence to a byte-level standard or implementation, or extension beyond these five work items is implied.
