-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9ScalarCollisionTrials

/-! # A query-dependent bound for scalar B0 collisions

Average over the finite outside SHA table, keeping the actual search
with its original words and first-accepting siblings. A double count
controls the fraction of centres with many colliding replacements.
The size of the finite footprint does not enter the bound. -/

namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour
open OracleComp OracleSpec SharedShaXmd AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open DeviceBinding.PublicRounds ENNReal Star FieldCells
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

/-- If each fixed trial succeeds on at most an ε fraction of tables,
few tables can have more than the chosen number of successful trials. -/
theorem manyTrials_le {D W : Type} [Fintype D] [SampleableType D] [Fintype W]
    (p : D → W → Prop) (cut : ℕ) {ε : ℝ≥0∞}
    (h : ∀ w, Pr{let t ← $ᵗ D}[p t w] ≤ ε) :
    Pr{let t ← $ᵗ D}[cut < (Finset.univ.filter (p t)).card] ≤
      (Fintype.card W : ℝ≥0∞) * ε / (cut + 1 : ℕ) := by
  let large := Finset.univ.filter (fun t => cut < (Finset.univ.filter (p t)).card)
  let n := fun w => (Finset.univ.filter (fun t => p t w)).card
  have count : large.card * (cut + 1) ≤ ∑ w, n w := by
    calc
      _ = ∑ _t ∈ large, (cut + 1) := by rw [Finset.sum_const,smul_eq_mul]
      _ ≤ ∑ t ∈ large, (Finset.univ.filter (p t)).card :=
        Finset.sum_le_sum fun _ ht => Nat.succ_le_of_lt (Finset.mem_filter.mp ht).2
      _ ≤ ∑ t, (Finset.univ.filter (p t)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by
        simpa only [Finset.sum_boole,Nat.cast_id,n] using
          (Finset.sum_comm (s := (Finset.univ : Finset D)) (t := (Finset.univ : Finset W))
            (f := fun t w => if p t w then 1 else (0 : ℕ)))
  rw [SampleableType.prEvent_uniformSample]
  apply (ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))).mpr
  change (large.card : ℝ≥0∞) / _ * _ ≤ _
  rw [mul_comm, ← mul_div_assoc, mul_comm, ← Nat.cast_mul]
  have point (w : W) : (n w : ℝ≥0∞) / Fintype.card D ≤ ε := by
    simpa only [SampleableType.prEvent_uniformSample,n] using h w
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr count) _).trans ?_
  rw [Nat.cast_sum, ENNReal.sum_div]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun w _ => point w)).trans_eq (by simp)

variable {A : Type} (msg : A → Fin 3 → ByteArray) (P : OracleComp RawSHA A)
  {b n : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin n)

theorem manyScalarTrials_bound {q : ℕ} (costP : IsQueryBoundP P (fun _ => True) q)
    (K : Finset ByteArray) (covers : scalarTrialKeys msg P C number ⊆ K) (cut : ℕ) (c : Words n) :
    Pr{let t ← $ᵗ (↥K → BindingDigest)}[manyScalarTrials msg P (sha C number (extend K t) c) cut] ≤
      3 * ((Fintype.card BindingDigest : ℝ≥0∞) * scalarBirthday q / (cut + 1 : ℕ)) := by
  let trial := fun i t => scalarTrial msg P (sha C number (extend K t) c) i
  have heavy := fun i => manyTrials_le (trial i) cut (scalarTrial_bound msg P C number costP K covers c i)
  have bound := (prEvent_exists_le_card_mul ($ᵗ (↥K → BindingDigest) : ProbComp _)
      (fun i t => cut < (Finset.univ.filter (trial i t)).card) heavy)
  rw [Fintype.card_fin,Nat.cast_ofNat] at bound
  exact bound

/-- Average a pointwise search loss over the uniform outside table.
The auxiliary event depends only on this table and independent original
coordinates, so it can be bounded for each fixed coordinate vector. -/
theorem averageTrials_le {D W : Type} [Fintype D] [SampleableType D] [Fintype W] [SampleableType W]
    {Z : Type} (E : D → ProbComp Z) (event : D → Z → Prop) (bad : D → W → Prop)
    {a b : ℝ≥0∞} (point : ∀ t, Pr{let z ← E t}[event t z] ≤ a + Pr{let w ← $ᵗ W}[bad t w])
    (rows : ∀ w, Pr{let t ← $ᵗ D}[bad t w] ≤ b) :
    Pr{let tz ← (do let t ← $ᵗ D
                    let z ← E t
                    pure (t,z))}[event tz.1 tz.2] ≤ a + b := by
  let pair := fun (t : D) (w : W) => (pure (t,w) : ProbComp _)
  let check := fun p : D × W => bad p.1 p.2
  have swap := (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ D : ProbComp _) ($ᵗ W) pair).prEvent_eq check
  have bound : Pr{let tw ← (do let t ← $ᵗ D
                               let w ← $ᵗ W
                               pair t w)}[check tw] ≤ b := by
    rw [swap]
    apply prEvent_bind_le_of_forall_le
    intro w
    simpa only [pair,check,prEvent_norm] using rows w
  rw [prEvent_bind_eq_sum_fintype] at bound ⊢
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, pair, check, prEvent_norm] at bound ⊢
  let wt := (Fintype.card D : ℝ≥0∞)⁻¹
  have mass : (∑ _t : D, wt * a) = a := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
    simp [wt,ENNReal.mul_inv_cancel]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun t _ => mul_le_mul_right (point t) wt)).trans ?_
  simp only [mul_add,Finset.sum_add_distrib]
  exact add_le_add mass.le bound

/-- The probability of a collision on any retained scalar sibling.
The threshold controls accounting only. No independence of the selected
centres or returned replacement words is assumed. -/
theorem scalarCollision_bound {q : ℕ} (costP : IsQueryBoundP P (fun _ => True) q)
    (K : Finset ByteArray) (covers : scalarTrialKeys msg P C number ⊆ K)
    (dev : A → DeviceFrame) (s : ∀ t, Selection C (extend K t) dev)
    (score : A → Bool) (cut : ℕ) :
    Pr{let tz ← (do let t ← $ᵗ (↥K → BindingDigest)
                    let z ← joint C number (extend K t) msg dev (s t) P score
                    pure (t,z))}[ScalarCollision C number (extend K tz.1) msg tz.2] ≤
      (((q+4 : ℕ) : ℝ≥0∞) * (cut + 1 : ℕ)) / Fintype.card BindingDigest +
      3 * ((Fintype.card BindingDigest : ℝ≥0∞) * scalarBirthday q / (cut + 1 : ℕ)) :=
  averageTrials_le (fun t => joint C number (extend K t) msg dev (s t) P score)
    (fun t => ScalarCollision C number (extend K t) msg)
    (fun t c => manyScalarTrials msg P (sha C number (extend K t) c) cut)
    (fun t => scalarCollision_cut msg P C number _ dev (s t) score costP cut)
    (manyScalarTrials_bound msg P C number costP K covers cut)

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour
