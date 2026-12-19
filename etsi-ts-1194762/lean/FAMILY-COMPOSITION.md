# Predicate families and presentations

[Proof baseline 3ea6295f](https://github.com/sirosfoundation/mcp/commit/3ea6295fffda7871c312881d69eb9e11981ea934) · 19 December 2026 · [branch](https://github.com/sirosfoundation/mcp/tree/codex/family-composition-simplification)

The goal is to qualify a collection of predicate proofs independently of credential authentication. Each installation must tie those proofs to the signed values and justify the access, setup and costs in its own security experiment. Completeness, knowledge, attribution and privacy have separate premises. In particular, evidence of honest behavior alone cannot justify knowledge for malicious submissions.

## Progress

| Package | Deliverable | Status |
|---|---|---|
| U0 | Check compatible interfaces, especially the two credential challenges in the keyed case | Running |
| U1 | Qualify a family before attachment, test incremental changes and one binding allowance | Planned |
| U2 | Core contract for public and keyed verification | Planned |
| U3 | Recover one original submission and one successful record. Retain the full observed execution in the honest and privacy results. | Planned |
| U4 | Derive applications and audit authentication dependencies | Planned |
| U5 | Install DATE and polynomial pseudonym on distinct inputs, with overlap and order as separate tests | Planned |
| U6 | Compare the four properties across five operations and record residual obligations | Planned |

Four tmux lanes on 9950-proof use separate Lean outputs and CPU sets. A handles families (14 GiB), B handles credentials and applications (18 GiB), C handles replay and issuer access (18 GiB) and D handles honest observations and privacy (14 GiB). The starting point is the previously checked Lean 4.36.0 baseline. Preflight verified prior source and compiled object hashes. Each proof milestone will record its own checks.

The first application milestone covers draft-15 BBS and PS. The second covers the typed, keyed BBS# extension. The oracle scope is one presentation with a shared logical table. The separate independent-setup results remain available. No deployed hash, wire interoperability, time complexity or unrestricted session claim is intended.
