-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket
import Socket.Proofs.InstanceBasic
import Socket.Proofs.InstanceExtraction
import Socket.Proofs.Extraction
import Socket.Proofs.S2
import Socket.Proofs.Unforge.Theorem
import Socket.Proofs.S1
import Socket.Proofs.Toy.Socket
import Socket.Proofs.Toy.Present
import Socket.Proofs.Priv.Stat
import Socket.Proofs.Derived.Bridge
import Socket.Proofs.S3.Theorem
import Socket.Proofs.ZK.Theorem

/-!
# The proofs

Every proof module, for the axiom audit (`scripts/AxiomAuditSocket.lean`). The statement and
definition files (`Socket.lean` and the modules it imports) are frozen; the proofs live under
`Socket/Proofs/`.
-/
