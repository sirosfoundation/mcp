-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.AdditionalCost
import Socket.Credential.AdditionalCall

/-! Charge a refusal once and a potential loss of freshness once. The estimate uses the original candidate before replacing the honest service, never an independence assumption on the auxiliary client. -/

namespace Socket.Credential.Pair.Service.Supplement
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
    (q : ProbComp (ExtOut Out Proof))
    (f : (Fin L → F) → Option (R₁ × R₂) → ProbComp (ExtOut Out Proof))

open Session (average average_mono average_le)
def candidate (y : ExtOut Out Proof) := (X.authOut y).map Prod.fst

theorem retain (m : Fin L → F) (r : Option (R₁ × R₂)) (w : ExtOut Out Proof)
    (hit : Report.event X k log w) :
    Report.event X k (Machine.record m r log) w ∨ candidate X w = some m := by
  rcases hit with ⟨v,a,saved,auth,fresh⟩ | exc
  · by_cases eq : v = m
    · exact .inr (by rw [candidate,saved,eq]; rfl)
    · refine .inl (.inl ⟨v,a,saved,auth,?_⟩)
      unfold Machine.record
      split <;> simp [eq,fresh]
  · exact .inl (.inr exc)

variable (ε δ η : ℝ≥0∞)
    (compare : ∀ m ∈ support draw, ∀ d ∈ support (J.draw k), J.returns k d m ≠ none →
      Session.tv q (f m (J.returns k d m)) ≤ ε)
    (deny : ∀ m ∈ support draw, Pr{let d ← J.draw k}[J.returns k d m = none] ≤ δ)
    (atom : ∀ m, Pr{let v ← draw}[v = m] ≤ η)
local notation "score" => (fun z => Report.event X (Prod.fst z)
  (Prod.snd (Prod.snd z)) (Prod.fst (Prod.snd z)))

include compare deny in
theorem one (m : Fin L → F) (hm : m ∈ support draw) :
    Pr{let w ← q}[Report.event X k log w] ≤
      Pr{let z ← (do
        let d ← J.draw k
        let r := J.returns k d m
        (fun w => (k,w,Machine.record m r log)) <$> f m r)}[score z] +
        ε + δ + Pr{let w ← q}[candidate X w = some m] := by
  classical
  let : MeasurableSpace (ExtOut Out Proof) := ⊤
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (deny m hm)) le_rfl)
  rw [distribute,← price_eq (J.draw k)]
  conv_lhs => rw [← avgConst (J.draw k) (Pr{let w ← q}[Report.event X k log w])]
  conv_rhs =>
    rhs
    rw [← avgConst (J.draw k) (Pr{let w ← q}[candidate X w = some m])]
  rw [← avgConst (J.draw k) ε,← avgAdd,← avgAdd,← avgAdd]
  refine average_mono _ _ _ ?_
  intro d hd
  rw [prEvent_map]
  by_cases h : J.returns k d m = none
  · simp only [price,ite_eq_left h]
    exact (prEvent_le_one _).trans ((le_add_left le_rfl).trans (le_add_right le_rfl))
  · simp only [price,ite_eq_right h,add_zero]
    refine (prEvent_mono _ _ _ (retain X k log m (J.returns k d m))).trans ?_
    refine (prEvent_or_le _ _ _).trans (add_le_add ?_ le_rfl)
    exact (prEvent_le_prEvent_add_measureETVDist q (f m (J.returns k d m))
      (Report.event X k (Machine.record m (J.returns k d m) log)) Measurable.of_discrete).trans
        (add_le_add le_rfl (compare m hm d hd h))

include compare deny atom in
theorem independent :
    Pr{let w ← q}[Report.event X k log w] ≤
      Pr{let z ← (do
        let m ← draw
        let d ← J.draw k
        let r := J.returns k d m
        (fun w => (k,w,Machine.record m r log)) <$> f m r)}[score z] +
        (ε + δ + η) := by
  have cmp := average_mono draw _ _ (one X J draw k log q f ε δ compare deny)
  rw [avgConst,avgAdd,avgAdd,avgAdd,avgConst,avgConst] at cmp
  rw [distribute]
  simp only [← add_assoc]
  exact cmp.trans (add_le_add le_rfl (collision draw q (candidate X) η atom))

end Socket.Credential.Pair.Service.Supplement
