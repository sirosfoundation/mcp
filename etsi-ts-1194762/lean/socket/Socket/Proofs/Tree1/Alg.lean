-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Extraction
import Socket.Statements.TreeOneRound

/-!
# P4.1 (XT₁) The extractor for one-round trees

The extractor `treeAlg` of the one-round statements and its parts (`LayoutProof.entry?`, `need`,
`sib`, `compat0`, `greedySel`, `troundAt`, `treeCore`, `buildWit`) are defined in
`Socket/TreeAlg.lean`; this module gathers the imports of their proofs (`Socket/Proofs/Tree1/`).
-/
