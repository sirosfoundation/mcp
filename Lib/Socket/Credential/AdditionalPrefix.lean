-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.AdditionalCall

/-! The additional request follows the ordinary entitled prefix. It is independent of the original history. Preserve it in the external signing trial. -/

namespace Socket.Credential.Pair.Service.Supplement
open Star OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {F G Msg H Chal Out B : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L)
  (J : FreshSigner I R₁ R₂ T)
  (real : I.Key → A.St → Cache H Chal → ProbComp (B × A.St × Cache H Chal))
  (draw : ProbComp (Fin L → F))
  (ideal : I.Public → A.St → Cache H Chal → (Fin L → F) → Option (R₁ × R₂) →
    ProbComp (A.St × Cache H Chal))
  (q₂ : ℕ)


noncomputable def forward :=
  X.cutClient A (fun _ s t => pure (s,t))
noncomputable def finish (pk : I.Public) (z : A.St × Cache H Chal)
    (m : Fin L → F) (r : Option (R₁ × R₂)) :=
  Prod.fst <$> (ideal pk z.1 z.2 m r >>= Report.late X A q₂)

noncomputable def send :=
  client (forward X A) draw (finish X A ideal q₂)

variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun u => u.isRight = true) s)
include hs in
theorem send_calls (pk : I.Public) :
    IsQueryBoundP (send X A draw ideal q₂ pk) (fun u => u.isRight = true) (s+1) :=
  calls _ _ _ s (X.cut_calls A _ s hs) pk

def package (z : I.Key × A.St × Cache H Chal × List (Fin L → Msg)) :=
  (z.1,(z.2.1,z.2.2.1),z.2.2.2.map fun m => X.frame.enc ∘ m)

include hs in
theorem send_law :
    onlineTrial J (send X A draw ideal q₂) =ᵈ
      (X.onlineStart J A >>= fun z =>
        complete J draw (finish X A ideal q₂) (package X A z)) := by
  rw [send,law]
  refine ((X.cut_law J A (fun _ st t => pure (st,t)) s hs).bind_left
    (complete J draw (finish X A ideal q₂))).trans ?_
  simp only [map_pure,bind_assoc,pure_bind]
  exact EvalDistEq.rfl

noncomputable def issuerRisk :=
  Pr{let z ← onlineTrial J (send X A draw ideal q₂)}[Report.event X z.1 z.2.2 z.2.1]

end Socket.Credential.Pair.Service.Supplement
