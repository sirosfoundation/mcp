# BBS# with DATE — progress on 18 December 2026

This branch tests one hidden attribute, an existing DATE predicate and a keyed credential with a holder proof. It uses three tagged logical challenges. It is a typed extension of BBS#. No wire-format, public verification, signing-security or deployment claim follows from these tests.

## Contract status

| Item | Integrated result | Next check or limit |
| --- | --- | --- |
| K1 Authentication | `BbsSharp.reader_sound` joins validity and holder forks into one keyed reader for any compatible one-slot frame. | Successful output contains the holder scalar and authenticator. The issuer secret stays in the test. |
| K2 Selective disclosure | No disclosed attributes. | Outside this experiment. |
| K3 Opening | `Keyed.joined` instantiates the common frame. `Keyed.report_checked` verifies the actual native DATE opening on the same packet or a tested exceptional result. | Conflicting openings yield a checked generator relation. |
| K4 Knowledge | `Keyed.recovery` bounds accepted originals without an actual matching recovery. The explicit replay loss is q₁/card(N) + (q₂ + 6)ℓ/card(FieldWord). | Add four provider advantages. ℓ is the largest scalar fibre. `Keyed.recoveryCapped` uses stopped clients and adds (q₂ + 7)/(t + 1) once. |
| K5 Completeness | `Honest.failure_exact` gives failure 1 − (1 − 1/r)³ for an eligible raw request from any initial cache. `fixture_completeness` checks a concrete input. | Includes signing refusal and both wallet guards. Requires the specified units, uniform field draws, nonzero holder and numerator, range and setup premises. |
| K6 Privacy | `Privacy.public_trial` and `two_inputs` include refusal, wallet abort, release, actual decision and table from empty. `compare_after` prices earlier cells. | The presentation view excludes the issuance log and unblinded holder point. `same_input` retains actual signing details for the same input only. |
| K7 Request | `Replay.prefix_law` preserves the unfiltered prefix log, nonce, packet and three answers. | One uniform independent nonce with injective encoding following a prefix with at most q₁ occupied cells. The prover can read q₂ times before three appended reads. |
| K8 Attribution and cost | `Keyed.Delivered` checks a holder scalar, authenticator, precise DATE opening and one successful pre-nonce row with the same holder point and value. Each client uses ≤ s issuer calls. | ≤ q₂ + 7 expected complete phase-two runs or ≤ t + 1 stopped. A different valid tag for the same pair is covered. No signature-byte, enrollment-identity or total-time guarantee. |

Here r is the scalar field order. The nonce, request and digest function are shared in the privacy comparison. The observation excludes the signing log. Domain labels in the typed issuer log do not establish wire-domain separation.

## Provider obligations

The account in [SharpKeyedRecovery.lean](device-binding/DeviceBinding/SharpKeyedRecovery.lean) is for a fixed issuer. Its four terms measure success of public programs reporting a scalar for the issuer key, a holder/value giving a zero numerator, a nontrivial Pedersen generator relation, or a valid credential on an unlogged holder/value pair. Each program has the same pre-nonce signing interface. No smallness claim follows from fixing the issuer or generators. The last event includes zero or disallowed recovered holder points. Different pairs may have the same combined signed point.

The headline event is `Delivered`. The no-support corollary asks only for the existence of an opening and a logged in-range credential. It is weaker than recovery of the actual returned values. The dependency trace for the principal results reaches shared linear representation, scalar, DATE and cache utilities in BBS- and PS-named files. It does not use a previous credential scheme’s authentication theorem.

## Milestones

| Checkpoint | Scope | Validation |
| --- | --- | --- |
| Base · `4cd05c94` | Integrated 23 archived BBS# modules from `fc6053c1` on `bfb3cf23`. | Both aggregate imports passed. Axiom audit covered 829 declarations in these modules, 144 named queries and 3 additional definition checks. |
| First · `0b94f835` | Reusable reader, joint scan, verifier decomposition and cost, raw honest trial, public one-show simulation. | Strict checks and aggregate imports passed. Axiom audit covered 530 declarations in 19 new modules, 180 named checks. |
| Second · `199e4ea6` | Same-original pair bound, native DATE report, exact honest trial, issuer prefix and prior-cache privacy. | Strict checks and aggregate imports passed. Axiom audit covered 300 declarations in 14 new modules, 112 named checks. |
| Third · `f9a308b5` | Fixed-issuer recovery and operational cutoff, four report clients, online signing and privacy after actual issuance. | Strict checks and aggregate imports passed. Axiom audit covered 446 declarations in 18 new modules, 148 named checks. |

## Parallel work

| Lane | Next target |
| --- | --- |
| A | Sample the issuer after fixing the client family and recompute each registration. |
| B | Check the exact scalar fibre, nonce encoding and query accounting. |
| C | Handle sampled issuer admission and honest availability. |
| D | Tighten occupied-cell accounting and sample public issuer parameters. |

Lean 4.36.0. Validation reuses unchanged imports by digest. Each new module receives a strict check. Each integrated batch checks affected aggregate imports and transitive axiom dependencies of its declarations. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The branch leaves ACL2 unchanged.
