# Predicate families and presentations

[Proof baseline 3ea6295f](https://github.com/sirosfoundation/mcp/commit/3ea6295fffda7871c312881d69eb9e11981ea934) · 19 December 2026 · [branch](https://github.com/sirosfoundation/mcp/tree/codex/family-composition-simplification)

The goal is to qualify a collection of predicate proofs independently of credential authentication. Each installation must tie those proofs to the signed values and justify the access, setup and costs in its own security experiment. Completeness, knowledge, attribution and privacy have separate premises. In particular, evidence of honest behavior alone cannot justify knowledge for malicious submissions.

## Progress

| Package | Deliverable | Status |
|---|---|---|
| U0 | Check compatible interfaces, especially the two credential challenges in the keyed case | Feasible, scoped checks passed |
| U1 | Qualify a family before attachment, test incremental changes and one binding allowance | Joint extension and one binding charge checked |
| U2 | Core contract for public and keyed verification | Checked for single and multi-challenge core readers |
| U3 | Recover one original submission and one successful record. Retain the full observed execution in the honest and privacy results. | Checked the original marginal and general replay cost. Quantitative applications in progress |
| U4 | Derive applications and audit authentication dependencies | Public installations in progress |
| U5 | Install DATE and polynomial pseudonym on distinct inputs, with overlap and order as separate tests | Keyed four-slot frame wired to the same native readers |
| U6 | Compare the four properties across five operations and record residual obligations | Planned |

Four tmux lanes on 9950-proof use separate Lean outputs and CPU sets. A handles families (14 GiB), B handles credentials and applications (18 GiB), C handles replay and issuer access (18 GiB) and D handles honest observations and privacy (14 GiB). The starting point is the previously checked Lean 4.36.0 baseline. Preflight verified prior source and compiled object hashes. Each proof milestone will record its own checks.

The first application milestone covers draft-15 BBS and PS. The second covers the typed, keyed BBS# extension. The oracle scope is one presentation with a shared logical table. The separate independent-setup results remain available. No deployed hash, wire interoperability, time complexity or unrestricted session claim is intended.

### U0 · Separate credential evidence and predicate families at the shared oracle

[SharpBlockReplay.firstTwo](device-binding/DeviceBinding/SharpBlockReplay.lean) consumes the two credential challenges without DATE. The factorization preserves the actual credential return and DATE pair on the existing three-entry submission. The four-entry keyed game remains open. [FamilyBlocks](socket/Socket/Credential/FamilyBlocks.lean) separates the readers and applies the same alignment rule to knowledge and a successful-log scan. [FamilyQualification](socket/Socket/Credential/FamilyQualification.lean) extends a library of local contracts before any binding comparison. Extension of a directly qualified joint reader is a separate question. [FamilySchedule](socket/Socket/Credential/FamilySchedule.lean) appends a private block at an admitted prefix, preserving the writes on failure. Its privacy premise concerns the block starting from an individual state. Concrete instantiation must still check that premise.

Delta audit PASS. 4 modules, 56 declarations including 11 internal, 16 named. Only propext, Classical.choice, Quot.sound allowed.

### U1 · Extend a joint family before attachment and separate public and keyed cores

[Batch.extend](socket/Socket/Credential/FamilyExtend.lean) uses the old joint game and one new individual game. [Both projected experiments](socket/Socket/Credential/FamilyProject.lean) retain the original prover tape and the public parameters of the other side. There is no factorization premise on the old reader. [Batch.attachOnce](socket/Socket/Credential/FamilyAttachOnce.lean) gives knowledge and logged recovery at α + ((η + δ) + β), for credential error α, joint family error η, added error δ and one final binding allowance β. Issuance retains the actual forger and its cap. The saved comparison is conditional on the final client qualifying at the stated price. No unconditional projection to a subset is claimed.

[Native](socket/Socket/Credential/FamilyNative.lean) checks a predicate family independently of any credential scheme. [The DATE and PM certificate](device-binding/DeviceBinding/DatePmFamily.lean) uses the two native readers. [SharpBlockCore](device-binding/DeviceBinding/SharpBlockCore.lean) keeps the keyed test with the challenger. [SharpPmSetting](device-binding/DeviceBinding/SharpPmSetting.lean) extends the three-slot oracle setting with an independent PM tag and proves address multiplicity one and exact projection. [Ordered.presentation](socket/Socket/Credential/FamilyAssurance.lean) applies separate honest and privacy block contracts on the actual prefix, including the wallet and verifier tables. The required per-entry support conditions must be established for each application.

Delta audit PASS. 9 modules, 162 declarations including 39 internal, 70 named. Only propext, Classical.choice, Quot.sound allowed.

### U2 · Separate authentication from family evidence in online and keyed installations

[FamilyOnline](socket/Socket/Credential/FamilyOnline.lean) separates issuer authentication, member guarantees and installation wiring in the fresh-signer experiment. [BbsFamilyCore](socket/Socket/Credential/BbsFamilyCore.lean) retains both exceptional outcomes. [DatePmMembers](device-binding/DeviceBinding/DatePmMembers.lean) connects the two per-slot obligations to the same joint readers. [SharpPmFrame](device-binding/DeviceBinding/SharpPmFrame.lean) uses the keyed holder and validity evidence for one credential. It requires the nonzero PM seed policy at the actual signed indices. [FamilyTrial](socket/Socket/Credential/FamilyTrial.lean) retains every original outcome, with expected replay cost at most 1 + d(q + 2m) for m externally appended reads and multiplicity d. This counts complete runs of the second phase.

Delta audit PASS. 5 modules, 58 declarations including 23 internal, 25 named. Only propext, Classical.choice, Quot.sound allowed.
