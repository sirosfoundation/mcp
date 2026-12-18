# BBS# with DATE — progress on 18 December 2026

This branch tests one hidden attribute, an existing DATE predicate and a keyed credential with a holder proof. It uses three tagged logical challenges. It is a typed extension of BBS#. No wire-format, public verification, signing-security or deployment claim follows from these tests.

## Contract status

| Item | Integrated result | Next check or limit |
| --- | --- | --- |
| K1 Authentication | `BbsSharp.reader_sound` joins validity and holder forks into one keyed reader for any compatible one-slot frame. | Successful output contains the holder scalar and authenticator. The issuer secret stays in the test. |
| K2 Selective disclosure | No disclosed attributes. | Outside this experiment. |
| K3 Opening | Actual DATE extraction and core recovery share a commitment. The theorem preserves generator and conflicting-opening alternatives. | Connect the new reader directly to DATE. |
| K4 Knowledge | `BbsSharp.tested` accounts for a zero first factor by a scalar matching the issuer key and a zero third factor by a zero signed numerator. | Bound missing forks. The probabilities of both tested outcomes remain provider obligations. |
| K5 Completeness | `Honest.completeness` gives failure ≤ 3/r for one eligible raw request, including signing refusals and wallet aborts. | Requires valid setup, policy, nonzero holder and numerator, range membership, cyclic blinding base and the specified sampler. |
| K6 Privacy | `Privacy.full_privacy` and `full_two` give exact one-show laws from an empty table for eligible issued credentials. | Public simulation includes the front on abort, packet if released, full cache and actual keyed decision when invoked. No issuer exponent in the simulator. |
| K7 Request | `Replay.decision` separates the public predicates from keyed scoring. `Replay.original_law` preserves the packet and three answers. | Price any pre-nonce reads. |
| K8 Attribution and cost | `Frame.holder_attribution` scans for holder and encoded vector in the same row. `Replay.cost` gives ≤ q₂ + 7 expected complete runs with three final reads outside q₂. | Instantiate with an actual issuing client. No authentication security assumption has been discharged. |

Here r is the scalar field order. The nonce, request and digest function are shared in the privacy comparison. The observation excludes the signing log. Domain labels in the typed issuer log do not establish wire-domain separation.

## Milestones

| Checkpoint | Scope | Validation |
| --- | --- | --- |
| Base · `4cd05c94` | Integrated 23 archived BBS# modules from `fc6053c1` on `bfb3cf23`. | Both aggregate imports passed. Axiom audit covered 829 declarations in these modules, 144 named queries and 3 additional definition checks. |
| First · `0b94f835` | Reusable reader, joint scan, verifier decomposition and cost, raw honest trial, public one-show simulation. | Strict checks and aggregate imports passed. Axiom audit covered 530 declarations in 19 new modules, 180 named checks. |

## Parallel work

| Lane | Next target |
| --- | --- |
| A | Connect the reader and public alternatives to DATE and one successful record. |
| B | Preserve three native forks under prior queries and quantify misses. |
| C | Check concrete admissibility, exact failure and stateful successful logging. |
| D | Price collisions on one covered prior table. |

Lean 4.36.0. Validation reuses unchanged imports by digest. Each new module receives a strict check. Each integrated batch checks affected aggregate imports and transitive axiom dependencies of its declarations. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The branch leaves ACL2 unchanged.
