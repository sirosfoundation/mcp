-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiVariableLog

/-! Charge a single supplementary collision at the original report with its variable log. -/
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
    (draw : ProbComp (Fin L → F)) (k : I.Key)
    (q : ProbComp (ExtOut Out Proof × List (Fin L → F)))
    (f : (Fin L → F) → Option (R₁ × R₂) → ProbComp (ExtOut Out Proof × List (Fin L → F)))

open Session (average average_mono average_le)
variable (ε δ η : ℝ≥0∞)
    (compare : ∀ m ∈ support draw, ∀ d ∈ support (J.draw k), J.returns k d m ≠ none →
      Session.tv q (f m (J.returns k d m)) ≤ ε)
    (deny : ∀ m ∈ support draw, Pr{let d ← J.draw k}[J.returns k d m = none] ≤ δ)
    (atom : ∀ m, Pr{let v ← draw}[v = m] ≤ η)
local notation "score" => (fun z => Report.event X (Prod.fst z)
  (Prod.snd (Prod.snd z)) (Prod.fst (Prod.snd z)))

include compare deny in
theorem one (m : Fin L → F) (hm : m ∈ support draw) :
    Pr{let w ← q}[Report.event X k w.2 w.1] ≤
      Pr{let z ← (do
        let d ← J.draw k
        let r := J.returns k d m
        (fun w : ExtOut Out Proof × List (Fin L → F) => (k,w.1,w.2 ++ Machine.record m r [])) <$> f m r)}[score z] +
        ε + δ + Pr{let w ← q}[candidate X w.1 = some m] := by
  classical
  let : MeasurableSpace (ExtOut Out Proof × List (Fin L → F)) := ⊤
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (deny m hm)) le_rfl)
  rw [distribute,← price_eq (J.draw k)]
  conv_lhs => rw [← avgConst (J.draw k) (Pr{let w ← q}[Report.event X k w.2 w.1])]
  conv_rhs =>
    rhs
    rw [← avgConst (J.draw k) (Pr{let w ← q}[candidate X w.1 = some m])]
  rw [← avgConst (J.draw k) ε,← avgAdd,← avgAdd,← avgAdd]
  refine average_mono _ _ _ ?_
  intro d hd
  rw [prEvent_map]
  by_cases h : J.returns k d m = none
  · simp only [price,ite_eq_left h]
    exact (prEvent_le_one _).trans ((le_add_left le_rfl).trans (le_add_right le_rfl))
  · simp only [price,ite_eq_right h,add_zero]
    refine (prEvent_mono _ _ _ (fun w : ExtOut Out Proof × List (Fin L → F) => retainLast X k w.2 m (J.returns k d m) w.1)).trans ?_
    refine (prEvent_or_le _ _ _).trans (add_le_add ?_ le_rfl)
    exact (prEvent_le_prEvent_add_measureETVDist q (f m (J.returns k d m))
      (fun w : ExtOut Out Proof × List (Fin L → F) => Report.event X k (w.2 ++ Machine.record m (J.returns k d m) []) w.1) Measurable.of_discrete).trans
        (add_le_add le_rfl (compare m hm d hd h))

include compare deny atom in
theorem independent :
    Pr{let w ← q}[Report.event X k w.2 w.1] ≤
      Pr{let z ← (do
        let m ← draw
        let d ← J.draw k
        let r := J.returns k d m
        (fun w : ExtOut Out Proof × List (Fin L → F) => (k,w.1,w.2 ++ Machine.record m r [])) <$> f m r)}[score z] +
        (ε + δ + η) := by
  have cmp := average_mono draw _ _ (one X J draw k q f ε δ compare deny)
  rw [avgConst,avgAdd,avgAdd,avgAdd,avgConst,avgConst] at cmp
  rw [distribute]
  simp only [← add_assoc]
  exact cmp.trans (add_le_add le_rfl (collision draw q (fun w : ExtOut Out Proof × List (Fin L → F) => candidate X w.1) η atom))

end Socket.Credential.Pair.Service.Supplement.Variable
