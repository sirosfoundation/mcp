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
import Socket.Proofs.Priv.BbsDateResampling
import Socket.Proofs.Priv.BbsDateProfileUnlink
import Socket.Proofs.Priv.BbsDateWordAcceptance
import Socket.Proofs.Priv.BbsDateUniformOpeningPrivacy
import Socket.Proofs.Priv.BbsDateWordGame
import Socket.Proofs.Priv.ScalarSampling
import Socket.Proofs.Derived.Bridge
import Socket.Proofs.S3.Theorem
import Socket.Proofs.ZK.Theorem
import Socket.Proofs.ZKT.Theorem
import Socket.Proofs.Tree.Joint
import Socket.Proofs.Tree.PrivPerfect
import Socket.Proofs.Tree.StatTree
import Socket.Proofs.Tree.S1Tree
import Socket.Proofs.Tree1.Theorem
import Socket.Proofs.Tree1.S2
import Socket.Proofs.UnforgeT.Theorem
import Socket.Proofs.TreeM.Joint
import Socket.Proofs.TreeM.Unforge
import Socket.Proofs.Toy.Tree
import Socket.Proofs.Toy.Rounds2
import Socket.Statements.S2TreeJoint
import Socket.Statements.UnforgeTree
import Socket.Statements.S1Tree
import Socket.Statements.S3Tree
import Socket.Statements.S3PrimeTree

/-!
# The proofs

Every proof module, for the axiom audit (`scripts/AxiomAuditSocket.lean`). The statement and
definition files (`Socket.lean` and the modules it imports) are frozen; the proofs live under
`Socket/Proofs/`. The M3 statement drafts (multi-round and mixed-layout forms, not imported by the
frozen `Socket.lean`) are imported here so that the audit covers them.
-/
