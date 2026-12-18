-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyFixedPrior
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! A mathematical probability mass function from a public screening
attempt. An outer option distinguishes screening failure from any real
wallet outcome, including a genuine rejection. The acceptance rate is
the inverse of 2^1152, so direct rejection sampling is impractical. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

namespace FixedPrior

namespace Normalized

variable {A : Type}

noncomputable def price : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 1152)⁻¹

theorem price_ne_zero : price ≠ 0 :=
  ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))

theorem price_ne_top : price ≠ ∞ :=
  ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by norm_num))

theorem price_le_one : price ≤ 1 := by
  apply ENNReal.inv_le_one.mpr
  exact one_le_pow₀ (by norm_num)

private def step (c : ProbComp (Option A)) : ProbComp (Option A) := do
  let word ← $ᵗ FieldWord
  if word = 0 then c else pure none

private theorem scale (c : ProbComp (Option A)) (E : Option A → Prop) (h : ¬ E none) :
    Pr{let z ← step c}[E z] =
      (Fintype.card FieldWord : ℝ≥0∞)⁻¹ * Pr{let z ← c}[E z] := by
  rw [step,prEvent_bind_eq_sum_fintype,Finset.sum_eq_single 0]
  · simp only [ite_true,SampleableType.prEvent_uniformSample_eq_singleton]
  · intro j _ ne
    rw [ite_eq_right ne]
    apply mul_eq_zero_of_right
    exact (prEvent_eq_zero_iff _ _).mpr (by simp [h])
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem price_identity :
    ((Fintype.card FieldWord : ℝ≥0∞)⁻¹)^3 = price := by
  change ((Fintype.card (Fin (2 ^ 384)) : ℝ≥0∞)⁻¹)^3 = price
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← ENNReal.inv_pow,← pow_mul]
  rfl

theorem selected (draw : ProbComp A) (E : Option A → Prop) (h : ¬ E none) :
    Pr{let z ← draw >>= Screen.priced}[E z] =
      price * Pr{let z ← draw}[E (some z)] := by
  classical
  rw [prEvent_bind_eq_tsum,prEvent_eq_tsum_ite draw (fun z => E (some z)),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  change _ * Pr{let z ← step (step (step (pure (some a))))}[E z] = _
  rw [scale _ E h,scale _ E h,scale _ E h,← price_identity,prEvent_pure]
  by_cases ha : E (some a)
  · simp [ha,pow_succ,mul_assoc,mul_comm]
  · simp [ha]

noncomputable def law (draw : ProbComp A) : PMF A :=
  ⟨fun a => Pr{let z ← draw}[z = a], CompleteLattice.summable.hasSum_iff.mpr (tsum_prEvent_eq_one draw)⟩

noncomputable def mass (attempt : ProbComp (Option A)) (a : A) : ℝ≥0∞ :=
  Pr{let z ← attempt}[z = some a]

/-- A total operation. The fallback can only be used off the scope
where the public attempt has positive success probability. -/
noncomputable def conditioned (attempt : ProbComp (Option A)) (fallback : ProbComp A) : PMF A :=
  if h : (∑' a, mass attempt a) ≠ 0 ∧ (∑' a, mass attempt a) ≠ ∞ then
    PMF.normalize (mass attempt) h.1 h.2
  else law fallback

theorem normalize (attempt : ProbComp (Option A)) (fallback draw : ProbComp A)
    (scale_mass : ∀ a, mass attempt a = price * Pr{let z ← draw}[z = a]) :
    conditioned attempt fallback = law draw := by
  have total : (∑' a, mass attempt a) = price := by
    simp_rw [scale_mass]
    rw [ENNReal.tsum_mul_left,tsum_prEvent_eq_one,mul_one]
  have finite : (∑' a, mass attempt a) ≠ 0 ∧ (∑' a, mass attempt a) ≠ ∞ := by
    rw [total]
    exact ⟨price_ne_zero,price_ne_top⟩
  rw [conditioned,dite_eq_left finite]
  ext a
  rw [PMF.normalize_apply,total,scale_mass,mul_comm price, mul_assoc,
    ENNReal.mul_inv_cancel price_ne_zero price_ne_top,mul_one]
  rfl

end Normalized
end FixedPrior

end DeviceBinding.SharpDate.Privacy
