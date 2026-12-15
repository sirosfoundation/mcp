-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AverageVariation
import Socket.Credential.Erasure

/-! # Public projection with private continuation data

The two prefixes may retain different hidden openings, including
opening coins used in prior proofs. Compare the next call only at
pairs of supported states with the same *visible* projection.
This charges its joint output distance once. -/

namespace Socket.Credential.Session
open OracleComp OracleSpec ENNReal MeasureTheory

variable {A B C Y : Type}
  (p : ProbComp A) (q : ProbComp B) (left : A → C) (right : B → C)
  (f : A → ProbComp Y) (g : B → ProbComp Y) (δ : B → ℝ≥0∞)
  (close : ∀ a ∈ support p, ∀ b ∈ support q, left a = right b → tv (f a) (g b) ≤ δ b)

include close

private theorem projected_test (test : Y → Prop) :
    Pr{let y ← p >>= f}[test y] ≤ Pr{let y ← q >>= g}[test y] +
      (tv (left <$> p) (right <$> q) + average q δ) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  let : MeasurableSpace Y := ⊤
  let score (c : C) := ⨆ a, ⨆ _ : a ∈ support p, ⨆ _ : left a = c,
    Pr{let y ← f a}[test y]
  have bounded : ∀ c, score c ≤ 1 :=
    fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => prEvent_le_one _
  have start : Pr{let y ← p >>= f}[test y] ≤ average (left <$> p) score := by
    rw [underMap,prEvent_bind_eq_lintegral_of_discrete]
    refine average_mono p _ _ fun a ha => ?_
    exact le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le rfl le_rfl))
  have finish : average (right <$> q) score ≤ Pr{let y ← q >>= g}[test y] + average q δ := by
    rw [underMap,prEvent_bind_eq_lintegral_of_discrete]
    unfold average
    rw [← lintegral_add_right _ Measurable.of_discrete]
    apply lintegral_mono_ae
    refine ae_evalDist_of_forall_mem_support q fun b hb => ?_
    refine iSup_le fun a => iSup_le fun ha => iSup_le fun he => ?_
    exact (prEvent_le_prEvent_add_measureETVDist (f a) (g b) test
      Measurable.of_discrete).trans (add_le_add le_rfl (close a ha b hb he))
  refine (start.trans (averageVariation _ (right <$> q) score bounded)).trans ?_
  rw [add_comm (tv _ _),← add_assoc]
  exact add_le_add finish le_rfl

/-- No independence between the hidden state and the public output
is assumed. The local loss may depend on the reached right-hand state. -/
theorem projected_bind :
    tv (p >>= f) (q >>= g) ≤ tv (left <$> p) (right <$> q) + average q δ := by
  let : MeasurableSpace Y := ⊤
  refine iSup_le fun E => ENNReal.absDiff_le_iff.mpr ?_
  have h := projected_test p q left right f g δ close (· ∈ E.1)
  have k := byComplement (q >>= g) (p >>= f) (· ∈ E.1) _
    (projected_test p q left right f g δ close (· ∉ E.1))
  rw [prEvent_eq_evalDist_of_discrete,prEvent_eq_evalDist_of_discrete] at h k
  exact ⟨h,k⟩

end Socket.Credential.Session
