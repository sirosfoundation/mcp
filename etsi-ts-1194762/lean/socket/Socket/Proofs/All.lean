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
import Socket.Proofs.Priv.BbsDatePackedProfile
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
import Socket.Credential.Agreement
import Socket.Credential.Alternatives
import Socket.Credential.AsymptoticLoss
import Socket.Credential.Attribution
import Socket.Credential.Bbs
import Socket.Credential.BbsGame
import Socket.Credential.BbsMixed
import Socket.Credential.BbsPublic
import Socket.Credential.Budget
import Socket.Credential.CacheReplay
import Socket.Credential.Example
import Socket.Credential.ExampleIssuer
import Socket.Credential.Experiment
import Socket.Credential.Family
import Socket.Credential.FiniteReports
import Socket.Credential.Forward
import Socket.Credential.IndependentCompleteness
import Socket.Credential.IndependentProduct
import Socket.Credential.IndependentSimulation
import Socket.Credential.IndexedComposition
import Socket.Credential.InitialLimit
import Socket.Credential.Interface
import Socket.Credential.Issuance
import Socket.Credential.IssuerTrial
import Socket.Credential.JointCapped
import Socket.Credential.JointPublic
import Socket.Credential.JointRecovery
import Socket.Credential.Limited
import Socket.Credential.LimitedClients
import Socket.Credential.Miss
import Socket.Credential.Mixed
import Socket.Credential.Overlap
import Socket.Credential.Pair
import Socket.Credential.PolynomialCutoff
import Socket.Credential.PositionAnswers
import Socket.Credential.Probability
import Socket.Credential.PublicProbability
import Socket.Credential.PublicRecovery
import Socket.Credential.PublicWitness
import Socket.Credential.ReplayTrace
import Socket.Credential.Retained
import Socket.Credential.RetainedLoss
import Socket.Credential.RunLimit
import Socket.Credential.SharedCoordinates
import Socket.Credential.TraceLimit
import Socket.Credential.Unforge
import Socket.Proofs.ZeroAbort
import Socket.Credential.CappedScans
import Socket.Credential.CoreSubstitution
import Socket.Credential.DisclosureKnowledge
import Socket.Credential.DisclosurePrograms
import Socket.Credential.DisclosureRequest
import Socket.Credential.ExampleTape
import Socket.Credential.Machine
import Socket.Credential.MachineAlternatives
import Socket.Credential.MachineCapped
import Socket.Credential.MachineGame
import Socket.Credential.MachineHistory
import Socket.Credential.MachineJoint
import Socket.Credential.MachineLimited
import Socket.Credential.MachineScans
import Socket.Credential.MachineTrace
import Socket.Credential.ProjectedAssembly
import Socket.Credential.ProjectedExperiment
import Socket.Credential.SingleRelation
import Socket.Credential.SubstitutionKnowledge
import Socket.Credential.TwoFormats

/-!
# The proofs

Every proof module, for the axiom audit (`scripts/AxiomAuditSocket.lean`). The statement and
definition files (`Socket.lean` and the modules it imports) are frozen; the proofs live under
`Socket/Proofs/`. The M3 statement drafts (multi-round and mixed-layout forms, not imported by the
frozen `Socket.lean`) are imported here so that the audit covers them.
-/
