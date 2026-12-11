# Anonymous multi-enrollment accountability

This crosswalk describes the registered game at [MCP `7159fb3`](https://github.com/sirosfoundation/mcp/commit/7159fb3bc07d1462398443b14b799efb6e948894). The endpoint is [`registeredAccountability_final_bound`](DeviceBinding/AnonymousRegisteredFinalAccountability.lean#L42) (`5e9c95b`). It combines the completed unexplained bound [`registeredUnexplained_le`](DeviceBinding/AnonymousRegisteredUnexplainedFinal.lean#L46) (`a1d6a97`) with [`registeredHonestFresh_le`](DeviceBinding/AnonymousRegisteredReturnedAccountability.lean#L42) (`7eaab1c`). The intermediate corollary at `018e0d5` keeps [`registeredAccountability_unexplained_bound`](DeviceBinding/AnonymousRegisteredAccountabilityUnexplained.lean) separate.

## Game and inequality

The registered game samples honest enrollment keys and runs the registered replay client. The original projection has the [original experiment's distribution](DeviceBinding/AnonymousRegisteredRecoveryGame.lean#L86), including duplicate-registration aborts and verifier rejects. The measured event includes an accepted original for which the returned witness fails to give a valid explanation and an accepted original with a returned explanation under an honest enrollment that did not sign the exact message in its original run. The latter uses that enrollment's log. An explanation for a controlled enrollment is allowed. The multi-user forgery trial checks the returned signature up to sign against the full log for its key, including replay. [Failure definition](DeviceBinding/AnonymousRegisteredRecoveryGame.lean#L70) · [Failure split](DeviceBinding/AnonymousRegisteredFailureSplit.lean#L43) · [Explanation](DeviceBinding/AnonymousEnrollmentAccountability.lean#L65)

```text
Pr[ret ← registeredAccountabilityGame; ∃ a, ret = some a ∧ a.failure base I]
  ≤ searchLoss + (T0 + T1 + T2 + T3 + T4 + T5 + T6 + T7 + T8)
    + (advantage(returnedScanClient) + replayPassCount(p, limbs, S, T, U, V) · s · 2/(p256Order−9))

qPre       = qKeys + qIssue
qOriginal  = 3h + s + r + 3 + fieldRoleCount(p)
reads      = limbs · reps + 18 + nativePaQueries(p)
passes     = 1 + S + limbs · T + fieldRoleCount(p) · U + V
replayPassCount = passes − 1
m          = 3 + 2 · limbs + 3 · |Option (PARoles(p))|
Q_client   = qPre + passes · (3 · (h + 2r + reads + 2) + s) + fieldRoleCount(p) · U
Q          = qPre + registeredSearchRowsSHA(base, p, S, T, U, V, h, s, r)
                  + registeredFieldB0Extra(p, U)
           = Q_client + passes · s + registeredFieldB0Extra(p, U)
Qsel       = Q_client + passes · s + 4m
Birthday(x) = ⌊x · (x−1)/2⌋ · 2/2^256

T0 = Pr[k ← family.keyGen; family.issuerModel.pk(k) ≠ issuer]
T1 = qPre · ν + (qPre · ν + qOriginal · (9 · qPre)/2^256)
T2 = Birthday(Q)
T3 = Birthday(Qsel)
T4 = adv(forgeExp I sg registeredIssuerForger)
T5 = adv(keyExp I registeredIssuerKeyer)
T6 = adv(relExp (allGens sg base.pedersen) registeredGenRelater)
T7 = adv(relExp [tomGT, tomHT] registeredTomRelater)
T8 = adv(relExp (allGens sg base.pedersen) registeredPedersenRelater)

searchLoss = registeredSearchSamplingLoss(base, p, 3h+s, r+reads,
                                          h+2r+1, ht, hx, hb, hs, S, T, U, V)
             + T1 + T2
```

All adversaries above have the arguments in the final declaration. The binomial count uses natural arithmetic before coercion to probability scalars. The shared-bit and separate-PA profiles use `fieldRoleCount(p)` equal to 1 and 129, and `nativePaQueries(p)` equal to 0 and 384, respectively. `S` counts SHAKE trials, `T` transfer trials per limb, `U` field trials per role, and `V` BBS trials. `ht`, `hx`, `hb` and `hs` are the search thresholds. The sum retains the separate T1 and T2 allowances inside `searchLoss` and after completed search. [Pass count](DeviceBinding/AnonymousRegisteredReplayRows.lean#L45) · [Field roles](DeviceBinding/AnonymousRegisteredScheduleCost.lean#L243) · [PA count](DeviceBinding/RegisteredVerifierReadsCost.lean#L125) · [Raw SHA count](DeviceBinding/AnonymousRegisteredSearchFinal.lean#L94) · [Field audit count](DeviceBinding/AnonymousRegisteredB0Collision.lean#L166)

## Term-to-experiment crosswalk

| Term | Experiment or event | Checked probability endpoint | Budget inputs and source |
| --- | --- | --- | --- |
| `searchLoss` | Accepted original lacks the complete partner set in the registered replay rows. | [`acceptedOriginal_missingPartners_le`](DeviceBinding/AnonymousRegisteredAcceptedSearchBound.lean#L46), used by [`registeredAccountability_residual_bound`](DeviceBinding/AnonymousRegisteredAccountabilityResidual.lean). | [`registeredSearchSamplingLoss`](DeviceBinding/AnonymousRegisteredSearchFinalCoupling.lean#L151) uses the per-row `3h+s`, `r+reads` and `h+2r+1` allowances plus the four trial limits and thresholds. Add T1 and T2 as shown above. |
| T0 | The issuer public key sampled for the original run differs from the configured verifier key. | [`registeredEvidenceAnnotatedSelectedReportRun_issuerMismatch_le`](DeviceBinding/AnonymousRegisteredSelectedFailureTransport.lean#L48). | One issuer key draw from `family.keyGen`. The mismatch probability is explicit. |
| T1 | Prior reads obstruct freshness of the selected addresses. | [`registeredEvidenceAnnotatedSelectedReportRun_prior_le`](DeviceBinding/AnonymousRegisteredSelectedCombinedProjection.lean#L74). | `qPre`, `qOriginal`, and nonce point-mass cap `ν`. The two `qPre · ν` terms and the SHA cross term are retained. |
| T2 | Public SHA collision in the field first-block report. | [`registeredEvidenceAnnotatedSelectedReportRun_field_le`](DeviceBinding/AnonymousRegisteredSelectedCombinedProjection.lean#L108). | `Q` includes the raw producer, signer hash reads and extra field first-block report reads. [Raw producer budget](DeviceBinding/AnonymousRegisteredB0Collision.lean#L360) |
| T3 | Selected hash collision or BBS first-block collision. One detector covers both. | [`registeredEvidenceAnnotatedSelectedReportRun_selected_le_encoded`](DeviceBinding/AnonymousRegisteredSelectedCombinedProjection.lean#L134) with [collision detection](DeviceBinding/AnonymousRegisteredSelectedTraceDetector.lean#L33). | `Qsel` adds `passes · s` signer reads and at most `4m` audit reads to `Q_client`. [Producer and audit budgets](DeviceBinding/AnonymousRegisteredSelectedAuditEncoded.lean#L38) |
| T4 | `forgeExp` accepts a signature equation for an extracted vector absent from the issuer's successful-signature log. | [`registeredEvidenceAnnotatedSelectedReportRun_forge_le_adv`](DeviceBinding/AnonymousRegisteredIssuerSelectedEventBound.lean#L114); [`registeredIssuerForger_game`](DeviceBinding/AnonymousRegisteredIssuerEvidenceDistribution.lean#L190). | At most `qSign` issuer signing requests under `issueCount`, and query-bound equivalence with the shared challenger program. [Signing cap](DeviceBinding/AnonymousRegisteredIssuerEvidenceDistribution.lean#L163) · [Query-bound equivalence](DeviceBinding/AnonymousRegisteredIssuerQueryBudget.lean#L27) |
| T5 | `keyExp` accepts recovery of the issuer's secret scalar. | [`registeredEvidenceAnnotatedSelectedReportRun_key_le_adv`](DeviceBinding/AnonymousRegisteredIssuerSelectedEventBound.lean#L135); [`registeredIssuerKeyer_game`](DeviceBinding/AnonymousRegisteredIssuerEvidenceDistribution.lean#L215). | At most `qSign` issuer signing requests under `issueCount`, and the same query-bound equivalence. [Signing cap](DeviceBinding/AnonymousRegisteredIssuerEvidenceDistribution.lean#L175) · [Query-bound equivalence](DeviceBinding/AnonymousRegisteredIssuerQueryBudget.lean#L40) |
| T6 | `relExp (allGens sg base.pedersen)` on the extracted BBS generator relation. | [`registeredEvidenceAnnotatedSelectedReportRun_gen_le_adv`](DeviceBinding/AnonymousRegisteredRelationSelectedBound.lean#L60). | One local evidence run plus the pure BBS-vector output map. Zero external challenger queries. [Reduction](DeviceBinding/AnonymousRegisteredUnexplainedRelationGames.lean#L214) |
| T7 | `relExp [tomGT, tomHT]` on the extracted Tom opening relation. | [`registeredEvidenceAnnotatedSelectedReportRun_tom_le_adv`](DeviceBinding/AnonymousRegisteredRelationSelectedBound.lean#L85). | One local evidence run plus the pure Tom-vector output map. Zero external challenger queries. [Reduction](DeviceBinding/AnonymousRegisteredUnexplainedRelationGames.lean#L220) |
| T8 | `relExp (allGens sg base.pedersen)` on the Pedersen opening relation padded with zero BBS coefficients. | [`registeredEvidenceAnnotatedSelectedReportRun_pedersen_le_adv`](DeviceBinding/AnonymousRegisteredRelationSelectedBound.lean#L109). | One local evidence run plus the pure padded-vector output map. Zero external challenger queries. [Reduction](DeviceBinding/AnonymousRegisteredUnexplainedRelationGames.lean#L227) |
| Scan advantage | Multi-user strong ECDSA forgery up to sign using the returned signature against the complete log for a matching honest key. | [`registeredHonestFresh_returnedScan_bound`](DeviceBinding/AnonymousRegisteredReturnedScan.lean#L359). | At most `passes · s` native signer calls and a SHA allowance of `Q_client + 1`. The postprocessing scan adds no calls. The spare read covers the challenger's final check. [Budget](DeviceBinding/AnonymousRegisteredReturnedAccountability.lean#L78) |
| Replay coincidence | On the same original message and its digest, an honest physical signing log has a point match up to sign despite freshness in that key's original log. The split law charges the match to replay. | [`registeredEvidenceRun_replayCollision`](DeviceBinding/AnonymousRegisteredHonestFreshBound.lean#L780). | At most `(passes−1) · s` suffix signer calls, with loss `2/(p256Order−9)` per call under the modeled randomized signer. [Suffix budget](DeviceBinding/AnonymousRegisteredHonestFreshBound.lean#L658) |

`forgeExp`, `keyExp` and `relExp` are the [socket experiments](../socket/Socket/Games.lean#L73). T6–T8 concern **fixed-generator relations**. A relation has a nonzero coefficient vector of the right length whose weighted sum of generators is zero. `allGens` orders the BBS generators before `Y0, Y1`, so the T8 coefficient padding preserves the relation. The local execution of E can still sample coins and simulate the issuer and public tables. The zero external-query count does not bound that work. [Generator order and relation](../socket/Socket/Group.lean#L60)

## Query accounting

| Quantity | Checked interpretation |
| --- | --- |
| `qKeys` and `qIssue` | Raw public hash requests in controlled-key selection and pre-nonce issuance, respectively. A SHA or SHAKE request counts even on a cache hit. Private coins and issuance calls are excluded. [Cost predicates](DeviceBinding/AnonymousPrefixBudget.lean#L15) |
| `h`, `s` and `r` | Per input, at most `h` wallet SHA/SHAKE/XMD requests before expansion, `s` wallet device signing requests, and `r` verifier-source requests of either kind at the prescribed encoded nonce. [Wallet public-cost predicate](DeviceBinding/AnonymousProducerPublicCost.lean#L12) · [Endpoint premises](DeviceBinding/AnonymousRegisteredFinalAccountability.lean#L57) |
| `h+2r+1` | Logical SHAKE requests per registered row under the endpoint's bounds. The row can read the source twice, and the native observer can request one SHAKE word. [Per-row SHAKE cap](DeviceBinding/AnonymousScheduleShakeCost.lean#L138) |
| `3h+s` and `r+reads` | Wallet raw SHA allowance with XMD expanded and signing digest reads charged, and parsed readback allowance in the sampling loss. [Search and component caps](DeviceBinding/AnonymousRegisteredSearchFinalCoupling.lean#L151) |
| `Q_client`, `Q`, `Qsel` | `Q_client` bounds the encoded-nonce replay client's SHA port. `Q` and `Qsel` increase this accounting for the raw experiment's signer reads and the relevant field or selected audit. [Encoded-nonce SHA cap](DeviceBinding/AnonymousRegisteredSelectedAuditEncoded.lean#L36) · [Field cap](DeviceBinding/AnonymousRegisteredSelectedCombinedProjection.lean#L106) · [Selected cap](DeviceBinding/AnonymousRegisteredSelectedCombinedProjection.lean#L132) |
| `passes · s` and `(passes−1) · s` | Checked device signer caps for the scan client and the compiled replay suffix, respectively. [Scan budget](DeviceBinding/AnonymousRegisteredReturnedAccountability.lean#L80) · [Replay suffix budget](DeviceBinding/AnonymousRegisteredHonestFreshBound.lean#L659) |
| `qSign` | An additional premise for the two issuer signing budget lemmas. Every `pre pk owners` makes at most `qSign` issuance requests under `issueCount`; the actual forger and key recovery reduction each make at most that many BBS signing requests. This budget premise is separate from the probability inequality. [Issuer budgets](DeviceBinding/AnonymousRegisteredIssuerEvidenceDistribution.lean#L163) |

Under approved §3(c), the issuer reductions preserve every query bound of their shared challenger body, as witnessed by the two `queryBudget_iff` lemmas. The issuer bridge matches the output law and can reorder independent draws. The model establishes no literal hash-and-coin trace identity with E, no numeric cap on arbitrary local coin draws, and no total running-time bound. The encoded-nonce SHA and SHAKE counts above refer to the stated replay, audit or row programs. [Issuer evidence law](DeviceBinding/AnonymousRegisteredIssuerEvidenceDistribution.lean#L81) · [Budget equivalence](DeviceBinding/AnonymousRegisteredIssuerQueryBudget.lean#L25)

## Premises and scope

The endpoint takes a registered `family` with a configured issuer whose public point equals `base.issuer` (`point`), two scalar verifier ports and their plugins, the additional acceptance predicate `ok`, the profile `p`, installed configurations and row plan, the fixed source interpretation, a usable enrollment schema, and programs for key choice, issuance, wallet, request and source reading. Nonces are sampled from a `SampleableType`. The pairing target has the group, module and decidable-equality instances in the declaration. [Endpoint parameters](DeviceBinding/AnonymousRegisteredFinalAccountability.lean#L13) · [Registered family](bridge/ConfiguredRawAuthentication.lean#L22)

| Named premise | Meaning |
| --- | --- |
| `valid` and `fitI` | The transfer configuration is valid and `limbs · reps ≤ 65,536`. |
| `binding` | The fixed source interpretation agrees with the registered full-envelope scope, BBS suite and EPH registration, including the pairing, generators and width. [Source binding](bridge/OriginalAcceptedSource.lean#L33) |
| `inj` | `family.nonce` is injective. |
| `nonceMap` | A request for any profile and key at `family.nonceBytes n` carries those nonce bytes. |
| `request` | For the selected profile, the request at those bytes is exactly `template.atNonce (family.nonce n)`. |
| `domain` and `installed` | The registered BBS domain hash of `configuredDomainPayload base` returns the scalar represented by `domain`. |
| `provision` | For sampled honest keys and a reached setup with context and nonce, a retained accepted original satisfying `OriginalRowReads` has the installed domain in its actual SHA world. For every successful source reading of its message, the premise supplies `OriginalAcceptedSource` for that original wire, the published rows, SHA and SHAKE worlds, and the returned message. [Source facts](bridge/OriginalAcceptedSource.lean#L49) |
| `keyBound`, `issueBound`, `walletBound`, `signBound`, `sourceBound` | The five query caps listed above, uniformly over their inputs. |
| `ν` and `mass` | `ν` bounds the probability mass of sampling each particular nonce. |
| `indexes` | The registered layout's signed limb index map equals `schema.deviceIndex`. |

The registered game uses pre-nonce issuance, randomized P-256 signing, individual mode-1 verification, one shared ideal public SHA-256 table and a separate ideal SHAKE256 table. Recovery chooses the enrollment without a verifier account selector. An independently fixed target account, unlinkability, and an unconditional application to deployment bytes are separate claims. Applying the theorem to a deployment requires the registered issuer/domain setup and the accepted-source correspondence used in `binding` and `provision`. The probability loss and query caps support a theorem in this game. Concrete bit security would also require an efficient reduction and quantitative bounds for the named advantages.

## Checked diagnostics

| Case | Lean check |
| --- | --- |
| Another device signs the same message | [Per-key log independence](DeviceBinding/AnonymousAccountabilityLogDiagnostics.lean#L18) preserves original freshness, strong freshness in the full log and the replay-point test for the attributed key. |
| A controlled key explains its own presentation | [Controlled owner](DeviceBinding/AnonymousAccountabilityLogDiagnostics.lean#L43) excludes the honest-fresh event. The [accountability corollary](DeviceBinding/AnonymousAccountabilityLogDiagnostics.lean#L57) also rules out a recovery miss for that witness. |
| The attributed key signed in the original run | [Original successful reply](DeviceBinding/AnonymousAccountabilityReplayDiagnostics.lean#L22) rules out honest freshness for the exact accepted message. |
| The attributed key signed the message only during replay | [Full-log freshness and replay coincidence](DeviceBinding/AnonymousAccountabilityReplayDiagnostics.lean#L42) preserve original freshness and check the returned signature against all replay replies for that key. |
