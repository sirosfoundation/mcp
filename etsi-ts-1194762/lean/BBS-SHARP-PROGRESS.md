# BBS# with DATE — progress on 18 December 2026

This branch tests one hidden attribute, an existing DATE predicate and a keyed credential with a holder proof. It uses three tagged logical challenges. It is a typed extension of BBS#. No wire-format, public verification, signing-security or deployment claim follows from these tests.

## Contract status

| Item | Integrated result | Next check or limit |
| --- | --- | --- |
| K1 Authentication | `BbsSharp.reader_sound` joins validity and holder forks into one keyed reader for any compatible one-slot frame. | Successful output contains the holder scalar and authenticator. The issuer secret stays in the test. |
| K2 Selective disclosure | No disclosed attributes. | Outside this experiment. |
| K3 Opening | `Keyed.framed_iff` equates delivery on an accepted packet to a certificate including `Frame.JointWitness` and `Frame.Explains` on the actual signed row. | The two native outputs use the same opening. `Sample.frame_recovery` carries the same loss and both cost bounds through this stronger statement. |
| K4 Knowledge | `Keyed.Sample.recovery` fixes the client before drawing a nonzero issuer key. It bounds accepted originals without an actual matching recovery. | Add four provider advantages to q₁/card(N) + (q₂ + 6)ℓ/2³⁸⁴. A stopped client adds (q₂ + 7)/(t + 1) once. `Replay.ell_exact` and `scalar_fee_tight` give the exact largest fibre. |
| K5 Completeness | `Keyed.Live.availability` uses a sampled key and one actual signing call. Honest acceptance is a = (1 − 1/r)³. `Registration.sampled_four_exact` gives exactly 4a expected complete phase-two runs from empty. | Four runs on each release including a replay miss. Zero on both stops. With an arbitrary prior the general bound is 10a. All statements require eligible inputs. |
| K6 Privacy | `Privacy.Exact.exact_sampled` gives TV to this public simulator exactly equal to the probability of release on an occupied query. `Sampled.coin_privacy` and `coin_two` give ≤ m/r³ even retaining issuer and signing exponents. | Inputs must be covered, including a common per-nonce cap for the cubic bound. The view omits signing request, unblinded holder point, tag and log. Recovery outputs, replay data and cost are private. |
| K7 Request | `Keyed.Sample.original_law` preserves the challenger’s issuer draw, unfiltered log, nonce, packet and three answers. | One uniform independent nonce with injective encoding following a prefix with ≤ q₁ reads. The prover can read q₂ times before three appended reads. |
| K8 Attribution and cost | `Keyed.Delivered` checks a holder scalar, authenticator, precise DATE opening and a successful pre-nonce row for that same holder point and value. Each client uses ≤ s issuer calls. `Sample.budget_split` retains the combined-point collision charge. | ≤ q₂ + 7 expected complete phase-two runs or ≤ t + 1 stopped. A different valid tag for the same pair is covered. No signature-byte, enrollment-identity or total-time guarantee. |

Here r is the scalar field order. The nonce, request and digest function are shared in the privacy comparison. The presentation-only observation excludes the signing log. Domain labels in the typed issuer log do not establish wire-domain separation.

## Provider obligations

[SharpSampleRecovery.lean](device-binding/DeviceBinding/SharpSampleRecovery.lean) draws the issuer key after fixing the reporting client. [SharpKeyedRecovery.lean](device-binding/DeviceBinding/SharpKeyedRecovery.lean) gives the fixed-key version. The four terms measure success of public programs reporting a scalar for the issuer key, a holder/value giving a zero numerator, a nontrivial Pedersen generator relation, or a valid credential on an unlogged holder/value pair. Each program has the same pre-nonce signing interface. No smallness claim follows from fixing the issuer or generators. The last event includes zero or disallowed recovered holder points. Different pairs may have the same combined signed point.

The headline event is `Delivered`. The no-support corollary asks only for the existence of an opening and a logged in-range credential. It is weaker than recovery of the actual returned values. The dependency trace for the principal results reaches shared linear representation, scalar, DATE and cache utilities in BBS- and PS-named files. It does not use a previous credential scheme’s authentication theorem.

For one eligible fixed wallet tape, `Keyed.exact_iff` equates exact delivery to finding the three compatible pairs on the real replay. `exact_bound` gives a miss probability at most 9ℓ/2³⁸⁴ from empty. The stronger identity of the authenticator applies to honest runs. For arbitrary provers the authentication on the logged pair may differ from the original response.

The covered-prior privacy estimate uses the specified independent draws and three injective offset coordinates for each tagged payload, including DATE. A simulator can suppress a collision where the wallet uses the prior reply. Both views include visible refusal, abort, digest on release, keyed decision and the full logical cache. `same_input` additionally retains signing details for a fixed input.

[SharpLiveSampled.lean](device-binding/DeviceBinding/SharpLiveSampled.lean) works in the honest one-call game. `Live.uniform_empty` discharges its replay premise from empty. `Live.ReturnedRun` compares the tag and signing exponent to the actual sole response and recovers the original holder. `Live.always` also identifies the original private blinding before the scoring tape is erased. `Live.observe_law` projects this same run to the public presentation with the issuer secret retained by the observer. The issuer secret is never a parameter of the simulation kernel.

[SharpPrivacyFixture.lean](device-binding/DeviceBinding/SharpPrivacyFixture.lean) checks that the original fixture policy forces one holder away from the original issuer. Its separate example admits a second holder at those keys. `PairTest.fresh_pair` uses two distinct values and holders for the same DATE request under this policy. Both succeed with positive probability. The example uses related generators for functional checks only.

[SharpSampleFrame.lean](device-binding/DeviceBinding/SharpSampleFrame.lean) gives the concrete logged interpretation of the common contract. [SharpReplayExact.lean](device-binding/DeviceBinding/SharpReplayExact.lean) and [SharpReplayCube.lean](device-binding/DeviceBinding/SharpReplayCube.lean) give `hitRate = onePass³` for an eligible fixed tape from empty. On that run the miss is at most 3(ℓ − 1)/(2³⁸⁴ − 1). A previously filled cell at any one of the three actual addresses prevents this particular replay from producing all pairs. The wallet still uses that reply and can accept. An untouched prior preserves the replay law, with all earlier cells retained in the wallet observation.

## Milestones

| Checkpoint | Scope | Validation |
| --- | --- | --- |
| Base · `4cd05c94` | Integrated 23 archived BBS# modules from `fc6053c1` on `bfb3cf23`. | Both aggregate imports passed. Axiom audit covered 829 declarations in these modules, 144 named queries and 3 additional definition checks. |
| First · `0b94f835` | Reusable reader, joint scan, verifier decomposition and cost, raw honest trial, public one-show simulation. | Strict checks and aggregate imports passed. Axiom audit covered 530 declarations in 19 new modules, 180 named checks. |
| Second · `199e4ea6` | Same-original pair bound, native DATE report, exact honest trial, issuer prefix and prior-cache privacy. | Strict checks and aggregate imports passed. Axiom audit covered 300 declarations in 14 new modules, 112 named checks. |
| Third · `f9a308b5` | Fixed-issuer recovery and operational cutoff, four report clients, online signing and privacy after actual issuance. | Strict checks and aggregate imports passed. Axiom audit covered 446 declarations in 18 new modules, 148 named checks. |
| Fourth · `133a1227` | Sampled registration, matching recovery clients, exact scalar fibre, earlier-cell privacy and signing assumptions. | Strict checks and aggregate imports passed. Axiom audit covered 448 declarations in 18 new modules, 178 named checks. |
| Fifth · `192376c6` | Exact honest output, sampled cache privacy, signing-point alternatives and replay cost. | Strict checks and aggregate imports passed. Axiom audit covered 332 declarations in 19 new modules, 94 named checks. |
| Sixth · `4d350f7b` | Scored one-call law with retained credential and aborts, direct row analysis, two-holder test and one-show simulation retaining issuer coins. | Strict checks and aggregate imports passed. Axiom audit covered 405 declarations in 23 new modules, 146 named checks. |
| Seventh · `b2a75e07` | Same-row frame theorem, exact four-run count from empty, fixed-query prior behavior and public contact. | Strict checks and aggregate imports passed. Axiom audit covered 364 declarations in 16 new modules, 86 named checks. |

## Parallel work

| Lane | Next target |
| --- | --- |
| A | Combine replay and public-contact probabilities on the same live run. |
| B | Derive the closed form of the exact one-word probability. |
| C | Project the checked contact and four-run laws through the online client. |
| D | Apply the exact prior charge at a single occupied DATE cell. |

Lean 4.36.0. Validation reuses unchanged imports by digest. Each new module receives a strict check. Each integrated batch checks affected aggregate imports and transitive axiom dependencies of its declarations. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The branch leaves ACL2 unchanged.
