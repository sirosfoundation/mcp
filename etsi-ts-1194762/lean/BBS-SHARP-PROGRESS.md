# BBS# with DATE — progress on 18 December 2026

This branch tests one hidden attribute, an existing DATE predicate and a keyed credential with a holder proof. It uses three tagged logical challenges. It is a typed extension of BBS#. No wire-format, public verification, signing-security or deployment claim follows from these tests.

## Contract status

| Item | Integrated result | Next check or limit |
| --- | --- | --- |
| K1 Authentication | Two compatible proof pairs yield a keyed credential and holder link under nonzero conditions. | Package the validity proof and holder proof as one reader. |
| K2 Selective disclosure | No disclosed attributes. | Outside this experiment. |
| K3 Opening | Actual DATE extraction and core recovery share a commitment. The theorem preserves generator and conflicting-opening alternatives. | Preserve both the value and the blinding in the joined result. |
| K4 Knowledge | Conditional extraction on compatible pairs. | Obtain the three pairs on the same original, retaining zero cases. |
| K5 Completeness | Eligible credentials and tapes verify. | Include signing refusals and wallet aborts. |
| K6 Privacy | Open. | One presentation, full view, initially empty logical cache. |
| K7 Request | Typed digest and nonce in the proof addresses. | Match the original verifier experiment, including repeated reads. |
| K8 Attribution and cost | Open. | Match the holder and value in one successful pre-nonce row. Count issuer calls and replay runs separately. |

## Milestones

| Checkpoint | Scope | Validation |
| --- | --- | --- |
| Base · `4cd05c94` | Integrated 23 archived BBS# modules from `fc6053c1` on `bfb3cf23`. | Both aggregate imports passed. Axiom audit covered 829 declarations in these modules, 144 named queries and 3 additional definition checks. |

## Parallel work

| Lane | Individually checked ahead of integration | In progress |
| --- | --- | --- |
| A | Holder-aware scan, duplicate and wrong-holder cases, generic frame attribution | Keyed reader and explicit exceptions |
| B | Acceptance equals public validity, holder and DATE checks with a separate keyed test | Unfiltered three-pair replay |
| C | Issuer algebra and wallet guard | One live signing request through verification |
| D | Public randomized points and fresh proof response law | Visible abort and complete table |

Lean 4.36.0. Validation reuses unchanged imports by digest. Each new module receives a strict check. Each integrated batch checks affected aggregate imports and transitive axiom dependencies of its declarations. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The branch leaves ACL2 unchanged.
