-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Censor

/-! # Two optional releases dominated by one unfiltered law

The baseline itself may already have an abort. Each release may
suppress arbitrary successful outputs. A common upper bound on the
*extra* abort mass suffices, even if different values are suppressed
and each choice is correlated with the original output. -/

namespace Socket.Credential.Session

open OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {A : Type}

private theorem sums (X : ProbComp A) (B : A → Prop) :
    Pr{let x ← X}[B x] + Pr{let x ← X}[¬ B x] = 1 := by
  simpa using (prEvent_eq_prEvent_and_add_prEvent_and_not X (fun _ => True) B).symm

theorem byComplement (X Y : ProbComp A) (B : A → Prop) (ε : ℝ≥0∞)
    (h : Pr{let x ← Y}[¬B x] ≤ Pr{let x ← X}[¬B x] + ε) :
    Pr{let x ← X}[B x] ≤ Pr{let x ← Y}[B x] + ε := by
  apply ENNReal.le_of_add_le_add_right (a := Pr{let x ← Y}[¬B x]) (prEvent_ne_top _)
  rw [add_right_comm _ ε,sums]
  exact (add_le_add le_rfl h).trans (by rw [← add_assoc,sums])

variable (X Y P : ProbComp (Option A)) (ε : ℝ≥0∞)
    (hx : ∀ B : Option A → Prop, ¬ B none → Pr{let x ← X}[B x] ≤ Pr{let x ← P}[B x])
    (hy : ∀ B : Option A → Prop, ¬ B none → Pr{let x ← Y}[B x] ≤ Pr{let x ← P}[B x])
    (ex : Pr{let x ← X}[x = none] ≤ Pr{let x ← P}[x = none] + ε)
    (ey : Pr{let x ← Y}[x = none] ≤ Pr{let x ← P}[x = none] + ε)

include hx ex in
theorem stopUp (B : Option A → Prop) (h : B none) :
    Pr{let x ← X}[B x] ≤ Pr{let x ← P}[B x] + ε := by
  have split (Z : ProbComp (Option A)) : Pr{let x ← Z}[B x] =
      Pr{let x ← Z}[x = none] + Pr{let x ← Z}[B x ∧ ¬x = none] := by
    rw [prEvent_eq_prEvent_and_add_prEvent_and_not Z B (· = none)]
    refine congrArg (· + _) (prEvent_congr Z _ _ ?_)
    intro x
    exact ⟨And.right,fun e => ⟨e.symm ▸ h,e⟩⟩
  rw [split X,split P,add_right_comm _ _ ε]
  exact add_le_add ex (hx _ (by simp))

include hx hy ex ey

private theorem toRight (B : Option A → Prop) :
    Pr{let x ← X}[B x] ≤ Pr{let x ← Y}[B x] + ε := by
  by_cases h : B none
  · have H := byComplement P Y B 0 ((hy _ (not_not.mpr h)).trans (le_self_add))
    rw [add_zero] at H
    exact (stopUp X P ε hx ex B h).trans (add_le_add H le_rfl)
  · exact (hx B h).trans (byComplement P Y B ε (stopUp Y P ε hy ey _ h))

theorem erasure_max : tv X Y ≤ ε := by
  let : MeasurableSpace (Option A) := ⊤
  refine iSup_le fun B => ?_
  apply ENNReal.absDiff_le_iff.mpr
  have H := toRight X Y P ε hx hy ex ey (· ∈ B.1)
  have J := toRight Y X P ε hy hx ey ex (· ∈ B.1)
  rw [prEvent_eq_evalDist_of_discrete,prEvent_eq_evalDist_of_discrete] at H J
  exact ⟨H,J⟩

end Socket.Credential.Session
