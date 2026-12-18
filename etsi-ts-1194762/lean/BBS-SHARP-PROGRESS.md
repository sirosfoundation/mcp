# BBS# with DATE — progress on 18 December 2026

This branch tests one hidden attribute, an existing DATE predicate and a keyed credential with a holder proof. It uses three tagged logical challenges. It is a typed extension of BBS#. No wire-format, public verification, signing-security or deployment claim follows from these tests.

## Contract status

| Item | Integrated result | Next check or limit |
| --- | --- | --- |
| K1 Authentication | `BbsSharp.reader_sound` joins validity and holder forks into one keyed reader for any compatible one-slot frame. | Successful output contains the holder scalar and authenticator. The issuer secret stays in the test. |
| K2 Selective disclosure | No disclosed attributes. | Outside this experiment. |
| K3 Opening | `Keyed.joined` instantiates the common frame. `Keyed.report_checked` verifies the actual native DATE opening on the same packet or a tested exceptional result. | Conflicting openings yield a checked generator relation. |
| K4 Knowledge | `Replay.prefix_replay` bounds acceptance without the three native pairs by q₁/|N| + (q₂ + 6)ℓ/|FieldWord|. | Add separate charges for the tested exceptions and issuance security. ℓ is the largest scalar fibre. |
| K5 Completeness | `Honest.failure_exact` gives failure 1 − (1 − 1/r)³ for an eligible raw request from any initial cache. `fixture_completeness` checks a concrete input. | Includes signing refusal and both wallet guards. Requires the specified units, uniform field draws, nonzero holder and numerator, range and setup premises. |
| K6 Privacy | `Privacy.full_privacy` and `full_two` are exact from empty. `prior_full_cost` is the exact hit probability on a passing draw for the prior-aware simulator. | One fixed cache. A cover of m relevant cells or distinct possible commitment points gives ≤ m/r, also for the two-real comparison. No fee for genuine aborts. |
| K7 Request | `Replay.prefix_law` preserves the unfiltered prefix log, nonce, packet and three answers. | One uniform independent nonce with injective encoding following a prefix with at most q₁ occupied cells. The prover can read q₂ times before three appended reads. |
| K8 Attribution and cost | `Honest.Online.start_logged` identifies actual successful entries. `Replay.prefix_cost` gives ≤ q₂ + 7 expected complete phase-two runs. | Finish the public reduction and join both on one log. Expected runs are not total time. |

Here r is the scalar field order. The nonce, request and digest function are shared in the privacy comparison. The observation excludes the signing log. Domain labels in the typed issuer log do not establish wire-domain separation.

## Milestones

| Checkpoint | Scope | Validation |
| --- | --- | --- |
| Base · `4cd05c94` | Integrated 23 archived BBS# modules from `fc6053c1` on `bfb3cf23`. | Both aggregate imports passed. Axiom audit covered 829 declarations in these modules, 144 named queries and 3 additional definition checks. |
| First · `0b94f835` | Reusable reader, joint scan, verifier decomposition and cost, raw honest trial, public one-show simulation. | Strict checks and aggregate imports passed. Axiom audit covered 530 declarations in 19 new modules, 180 named checks. |
| Second · `199e4ea6` | Same-original pair bound, native DATE report, exact honest trial, issuer prefix and prior-cache privacy. | Strict checks and aggregate imports passed. Axiom audit covered 300 declarations in 14 new modules, 112 named checks. |

## Parallel work

| Lane | Next target |
| --- | --- |
| A | Join the actual report and holder-specific log in the provider game. |
| B | Apply the prefix result to the live issuer and check operational stopping. |
| C | Account for signing calls and private successful logs in the forwarding client. |
| D | Project the one-request honest issuer trial onto the presentation view. |

Lean 4.36.0. Validation reuses unchanged imports by digest. Each new module receives a strict check. Each integrated batch checks affected aggregate imports and transitive axiom dependencies of its declarations. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The branch leaves ACL2 unchanged.
