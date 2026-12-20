-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateSimulator

/-! # First-message predictability for both group-level entries -/

open OracleComp OracleSpec ENNReal

namespace Socket

namespace BbsDate

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u : ℕ} [SampleableType F] [SampleableType (Nonzero F)]

/-- The nonzero signature randomizer gives a uniform nonzero point in the first message. -/
theorem commitPredictable_entry :
    CommitPredictable (entry (F := F) (G := G) (G₂ := G₂) (u := u))
      (Nat.card (Nonzero F) : ℝ≥0∞)⁻¹ := by
  intro s w a h
  have hw := (relatedCheck_iff s w).mp h
  simp only [entry, prEvent_map]
  refine (prEvent_mono _ _ (fun t : Tape F u => (points s w t.1).1 = a.Abar)
    fun t ht => congrArg First.Abar ht).trans ?_
  rw [SampleableType.prEvent_uniformSample_fst
    (β := Scalars F u) (fun r : Randomizers F => (points s w r).1 = a.Abar)]
  refine SampleableType.prEvent_uniformSample_prod_le_of_forall_snd _ fun r₂ => ?_
  refine SampleableType.prEvent_uniformSample_apply_eq_le
    (f := fun r₁ : Nonzero F => (r₁.val * r₂.val) • w.A) (fun x y hxy => ?_) _
  exact Subtype.ext (mul_right_cancel₀ r₂.property (smul_left_injective F hw.signature_nonzero hxy))

end BbsDate

namespace DateRange

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {n : ℕ} [SampleableType F] [DecidableEq G]

/-- The last digit's first message contains a fresh, injectively scaled mask at every range
length, including a one-digit range. -/
theorem commitPredictable_entry :
    CommitPredictable (entry (F := F) (G := G) (n := n)) (Nat.card F : ℝ≥0∞)⁻¹ := by
  intro s w a _
  simp only [entry, prEvent_map]
  refine (prEvent_mono _ _ (fun t : Tape F n => (first s w t).A (Fin.last n) = a.A (Fin.last n))
    fun t ht => congrArg (fun x => x.A (Fin.last n)) ht).trans ?_
  let p : Masks F n → Prop := fun m =>
    (m (Fin.last n)).1 • s.Y₀ + (m (Fin.last n)).2.1 • s.Y₁ = a.A (Fin.last n)
  change Pr{let t ← ($ᵗ Tape F n)}[p t.2] ≤ _
  calc
    _ = Pr{let m ← $ᵗ Masks F n}[p m] :=
      (SampleableType.prEvent_uniformSample_equiv (Equiv.prodComm (Masks F n) (Fin n → F))
        (fun x => p x.2)).symm.trans (SampleableType.prEvent_uniformSample_fst p)
    _ ≤ _ := by
      rw [SampleableType.prEvent_uniformSample_finSnoc]
      simp only [p, Fin.snoc_last]
      have h := prEvent_bind_bind_and ($ᵗ (Fin n → F × F × F) : ProbComp _)
        ($ᵗ (F × F × F)) (fun _ => True) (fun x => x.1 • s.Y₀ + x.2.1 • s.Y₁ = a.A (Fin.last n))
      simp only [true_and] at h
      rw [h, (SampleableType.prEvent_uniformSample_eq_one_iff (fun _ => True)).mpr (fun _ => trivial), one_mul]
      refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun ρ => ?_
      rw [SampleableType.prEvent_uniformSample_fst (β := F)
        (fun σ : F => ρ • s.Y₀ + σ • s.Y₁ = a.A (Fin.last n))]
      exact SampleableType.prEvent_uniformSample_apply_eq_le
        (f := fun σ : F => ρ • s.Y₀ + σ • s.Y₁)
        (fun x y h => s.cyclic.injective (add_left_cancel h)) _

end DateRange

end Socket
