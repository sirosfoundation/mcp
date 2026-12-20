-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.AdditionalSignature

/-! A supplementary call occurs before the interleaved service. The actual
log is newest first. Only the scoring event can permute the additional row. -/
namespace Socket.Credential.Pair.Service.Supplement.Variable
open Star OracleComp OracleSpec ENNReal MeasureTheory
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {F G Msg H Chal Out B : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable {R₁ R₂ T W : Type}
    (X : Pair I G Msg S) (J : FreshSigner I R₁ R₂ T)
    (draw : ProbComp (Fin L → F)) (k : I.Key) (log : List (Fin L → F))

theorem retainLast (m : Fin L → F) (r : Option (R₁ × R₂)) (w : ExtOut Out Proof)
    (hit : Report.event X k log w) :
    Report.event X k (log ++ Machine.record m r []) w ∨ candidate X w = some m := by
  rcases retain X k log m r w hit with h | h
  · left
    rcases h with ⟨v,a,saved,auth,fresh⟩ | exc
    · refine .inl ⟨v,a,saved,auth,?_⟩
      unfold Machine.record at *
      split <;> simp_all
    · exact .inr exc
  · exact .inr h

end Socket.Credential.Pair.Service.Supplement.Variable
