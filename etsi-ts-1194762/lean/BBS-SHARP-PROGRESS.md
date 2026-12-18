# BBS# with DATE — progress on 18 December 2026

This branch tests one hidden attribute, an existing DATE predicate and a keyed credential with a holder proof. It uses three tagged logical challenges. It is a typed extension of BBS#. No wire-format, public verification, signing-security or deployment claim follows from these tests.

## Contract status

| Item | Integrated result | Next check or limit |
| --- | --- | --- |
| K1 Authentication | `BbsSharp.reader_sound` joins validity and holder forks into one keyed reader for any compatible one-slot frame. | Successful output contains the holder scalar and authenticator. The issuer secret stays in the test. |
| K2 Selective disclosure | No disclosed attributes. | Outside this experiment. |
| K3 Opening | `Keyed.joined` instantiates the common frame. `Keyed.report_checked` verifies the actual native DATE opening on the same packet or a tested exceptional result. | Conflicting openings yield a checked generator relation. |
| K4 Knowledge | `Keyed.Sample.recovery` fixes the client before drawing a nonzero issuer key. It bounds accepted originals without an actual matching recovery. | Add four provider advantages to q₁/card(N) + (q₂ + 6)ℓ/2³⁸⁴. A stopped client adds (q₂ + 7)/(t + 1) once. `Replay.ell_exact` and `scalar_fee_tight` give the exact largest fibre. |
| K5 Completeness | `Honest.Online.Registration.sampled_exact` gives success (1 − 1/r)³ on a covered sampled registration. `sampled_bound` prices missing coverage once. | One eligible raw request, nonzero holder and numerator, specified units, uniform field draws and cyclic blinding base. The functional fixture has related bases. |
| K6 Privacy | `Privacy.public_trial` and `two_inputs` include refusal, wallet abort, release, actual decision and table from empty. `cubic_prior` and `cubic_two` give ≤ m/r³ for a fixed prior covered by m addresses. | The presentation view excludes the issuance log and unblinded holder point. `same_input` retains actual signing details for the same input only. |
| K7 Request | `Keyed.Sample.original_law` preserves the challenger’s issuer draw, unfiltered log, nonce, packet and three answers. | One uniform independent nonce with injective encoding following a prefix with ≤ q₁ reads. The prover can read q₂ times before three appended reads. |
| K8 Attribution and cost | `Keyed.Delivered` checks a holder scalar, authenticator, precise DATE opening and one successful pre-nonce row with the same holder point and value. Each client uses ≤ s issuer calls. | ≤ q₂ + 7 expected complete phase-two runs or ≤ t + 1 stopped. A different valid tag for the same pair is covered. No signature-byte, enrollment-identity or total-time guarantee. |

Here r is the scalar field order. The nonce, request and digest function are shared in the privacy comparison. The presentation-only observation excludes the signing log. Domain labels in the typed issuer log do not establish wire-domain separation.

## Provider obligations

[SharpSampleRecovery.lean](device-binding/DeviceBinding/SharpSampleRecovery.lean) draws the issuer key after fixing the reporting client. [SharpKeyedRecovery.lean](device-binding/DeviceBinding/SharpKeyedRecovery.lean) gives the fixed-key version. The four terms measure success of public programs reporting a scalar for the issuer key, a holder/value giving a zero numerator, a nontrivial Pedersen generator relation, or a valid credential on an unlogged holder/value pair. Each program has the same pre-nonce signing interface. No smallness claim follows from fixing the issuer or generators. The last event includes zero or disallowed recovered holder points. Different pairs may have the same combined signed point.

The headline event is `Delivered`. The no-support corollary asks only for the existence of an opening and a logged in-range credential. It is weaker than recovery of the actual returned values. The dependency trace for the principal results reaches shared linear representation, scalar, DATE and cache utilities in BBS- and PS-named files. It does not use a previous credential scheme’s authentication theorem.

## Milestones

| Checkpoint | Scope | Validation |
| --- | --- | --- |
| Base · `4cd05c94` | Integrated 23 archived BBS# modules from `fc6053c1` on `bfb3cf23`. | Both aggregate imports passed. Axiom audit covered 829 declarations in these modules, 144 named queries and 3 additional definition checks. |
| First · `0b94f835` | Reusable reader, joint scan, verifier decomposition and cost, raw honest trial, public one-show simulation. | Strict checks and aggregate imports passed. Axiom audit covered 530 declarations in 19 new modules, 180 named checks. |
| Second · `199e4ea6` | Same-original pair bound, native DATE report, exact honest trial, issuer prefix and prior-cache privacy. | Strict checks and aggregate imports passed. Axiom audit covered 300 declarations in 14 new modules, 112 named checks. |
| Third · `f9a308b5` | Fixed-issuer recovery and operational cutoff, four report clients, online signing and privacy after actual issuance. | Strict checks and aggregate imports passed. Axiom audit covered 446 declarations in 18 new modules, 148 named checks. |
| Fourth · `133a1227` | Sampled registration, matching recovery clients, exact scalar fibre, earlier-cell privacy and signing assumptions. | Strict checks and aggregate imports passed. Axiom audit covered 448 declarations in 18 new modules, 178 named checks. |

## Parallel work

| Lane | Next target |
| --- | --- |
| A | Specialize the sampled provider event and relate actual honest DATE returns to the log. |
| B | Check provenance of siblings for an eligible fixed tape. |
| C | Recover the credential and holder from the honest proof responses. |
| D | Quantify public observation across issuer draws and uncovered inputs. |

Lean 4.36.0. Validation reuses unchanged imports by digest. Each new module receives a strict check. Each integrated batch checks affected aggregate imports and transitive axiom dependencies of its declarations. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The branch leaves ACL2 unchanged.
