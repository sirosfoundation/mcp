# BBS# with DATE — progress on 18 December 2026

This branch tests one hidden attribute, an existing DATE predicate and a keyed credential with a holder proof. It uses three tagged logical challenges. It is a typed extension of BBS#. No wire-format, public verification, signing-security or deployment claim follows from these tests.

## Contract status

| Item | Integrated result | Next check or limit |
| --- | --- | --- |
| K1 Authentication | `BbsSharp.reader_sound` joins validity and holder forks into one keyed reader for any compatible one-slot frame. | Successful output contains the holder scalar and authenticator. The issuer secret stays in the test. |
| K2 Selective disclosure | No disclosed attributes. | Outside this experiment. |
| K3 Opening | `Keyed.joined` uses the common frame. `report_checked` checks native DATE on the same packet. `honest_valid` recovers the exact honest credential and blinding whenever the three pairs are obtained. | A general opening conflict pays a tested generator relation. `fixture_delivery` checks a supported raw issuance, replay and report with related bases. |
| K4 Knowledge | `Keyed.Sample.recovery` fixes the client before drawing a nonzero issuer key. It bounds accepted originals without an actual matching recovery. | Add four provider advantages to q₁/card(N) + (q₂ + 6)ℓ/2³⁸⁴. A stopped client adds (q₂ + 7)/(t + 1) once. `Replay.ell_exact` and `scalar_fee_tight` give the exact largest fibre. |
| K5 Completeness | `Keyed.Live.availability` uses a sampled key and one actual signing call. Honest acceptance is a = (1 − 1/r)³. From empty, joint failure to accept and recover is ≤ 1 − a + a·9ℓ/2³⁸⁴. | The two stop paths retain the original table and cost zero complete replay runs. Expected runs are ≤ 10a. The raw record and holder need coverage across installed keys. |
| K6 Privacy | `Privacy.Sampled.coin_fresh` and `coin_fresh_two` retain the issuer secret and signing exponent in the observed law. The simulator receives public data only. With m relevant prior cells `coin_privacy` and `coin_two` give ≤ m/r³. | Inputs must be covered, including a common per-nonce cap. The view omits signing request, unblinded holder point, tag and log. Recovery outputs, replay data and cost are private. |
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

## Parallel work

| Lane | Next target |
| --- | --- |
| A | Combine the exact replay charge, prior occupancy and privacy on one online client. |
| B | Lift the direct four-execution count from fixed rows to the replay law. |
| C | Characterize the exact dependence on a previously used query. |
| D | Check how much of the prior-cell charge is visible in the simulator’s stop probability. |

Lean 4.36.0. Validation reuses unchanged imports by digest. Each new module receives a strict check. Each integrated batch checks affected aggregate imports and transitive axiom dependencies of its declarations. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The branch leaves ACL2 unchanged.
