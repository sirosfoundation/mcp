-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.S1

/-! Exact fixed-oracle completeness when every local abort allowance vanishes. -/

open OracleComp OracleSpec ENNReal
namespace Socket
open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  {S : StarSetting m Stmt Proof Commit H Chal Out} [DecidableEq Chal]

/-- Retain assembly and valid inputs, including the opening distribution. -/
theorem s1_zero (h : Honest S)
    (complete : ∀ i, ProverComplete (S.fs i) (S.hashIn i) (h.rel i) (h.prover i) 0)
    (assembly : h.AssembleOK) (req : h.Req) (cred : h.Cred) (valid : h.Valid req cred)
    (f : H → Chal) :
    Pr{let r ← simulateQ (fnImpl f) (h.present req cred)}[
      ∃ o, r = some o ∧ S.accepts o (fun i => f (S.hashOf i o)) = true] = 1 := by
  apply le_antisymm (prEvent_le_one _)
  simpa using s1 h (fun _ => 0) complete assembly req cred valid f

end Socket
