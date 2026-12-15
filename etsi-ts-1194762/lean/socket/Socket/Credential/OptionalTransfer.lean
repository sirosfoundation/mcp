-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Erasure

/-! # Reuse an earlier privacy estimate through an optional public projection

A source attempt may refuse or suppress the plugin output after reads.
On either side the visible projection is dominated by the respective
uncensored plugin law. Only the real source needs an upper bound on
missing mass. A single total continuation reconstructs the new setting
from the common output, retaining the target cache and observer. -/

namespace Socket.Credential.Session.Replacement

open OracleComp OracleSpec ENNReal MeasureTheory
set_option maxHeartbeats 1300000
variable {A B C : Type}

def part (cut : A → Option B) (old : ProbComp A) (full : ProbComp B) : Prop :=
  ∀ test : B → Prop, Pr{let z ← old}[∃ b, cut z = some b ∧ test b] ≤
    Pr{let b ← full}[test b]

theorem unmask (cut : A → Option B) (old fake : ProbComp A) (r s : ProbComp B)
    (ε ρ : ℝ≥0∞) (earlier : tv old fake ≤ ε)
    (real : part cut old r) (model : part cut fake s)
    (missing : Pr{let z ← old}[cut z = none] ≤ ρ) :
    tv r s ≤ ε + ρ := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  have move (t : B → Prop) :
      Pr{let b ← r}[t b] ≤ Pr{let b ← s}[t b] + (ε + ρ) := by
    let visible := fun z => ∃ b, cut z = some b ∧ t b
    have access : Pr{let b ← r}[t b] ≤ Pr{let z ← old}[visible z] + ρ := by
      have comp : Pr{let b ← r}[t b] ≤ Pr{let z ← old}[¬ (∃ b, cut z = some b ∧ ¬ t b)] := by
        rw [prEvent_not_eq_one_sub]
        have h := tsub_le_tsub_left (real (fun b => ¬ t b)) 1
        rw [prEvent_not_eq_one_sub,ENNReal.sub_sub_cancel ENNReal.one_ne_top (prEvent_le_one _)] at h
        exact h
      refine comp.trans ?_
      refine le_trans (b := Pr{let z ← old}[visible z ∨ cut z = none]) ?_
        ((prEvent_or_le _ _ _).trans (add_le_add le_rfl missing))
      apply prEvent_mono
      intro z hz
      cases h : cut z with
      | none => exact Or.inr rfl
      | some b => exact Or.inl ⟨b,h,not_not.mp (fun bad => hz ⟨b,h,bad⟩)⟩
    rw [← add_assoc]
    refine access.trans (add_le_add ?_ le_rfl)
    exact (prEvent_le_prEvent_add_measureETVDist old fake visible Measurable.of_discrete).trans
      (add_le_add (model t) earlier)
  refine iSup_le fun t => ?_
  apply ENNReal.absDiff_le_iff.mpr
  have H := move (· ∈ t.1)
  have J := byComplement s r (· ∈ t.1) (ε+ρ) (move (fun b => ¬ b ∈ t.1))
  rw [prEvent_eq_evalDist_of_discrete,prEvent_eq_evalDist_of_discrete] at H J
  exact ⟨H,J⟩

/-- Only the public projection is shared. The two targets may have a
different issuer, answer addresses, table and failure type from the source. -/
theorem transfer (cut : A → Option B) (old fake : ProbComp A) (r s : ProbComp B)
    (join : B → ProbComp C) (new sim : ProbComp C)
    (ε ρ δ η : ℝ≥0∞) (earlier : tv old fake ≤ ε)
    (real : part cut old r) (model : part cut fake s)
    (missing : Pr{let z ← old}[cut z = none] ≤ ρ)
    (rebuild : tv new (r >>= join) ≤ δ) (install : tv (s >>= join) sim ≤ η) :
    tv new sim ≤ δ + ((ε + ρ) + η) := by
  let : MeasurableSpace C := ⊤
  have h := unmask cut old fake r s ε ρ earlier real model missing
  refine (measureETVDist_triangle new (r >>= join) sim).trans (add_le_add rebuild ?_)
  exact (measureETVDist_triangle _ (s >>= join) _).trans
    (add_le_add ((postprocess r s join).trans h) install)

end Socket.Credential.Session.Replacement
