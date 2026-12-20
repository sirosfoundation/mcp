-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDateNames
import DeviceBinding.BbsDateBlind

/-! # One prior charge for the two tagged cells

An old input fixes one point. Either role therefore fixes one
coordinate of the *same* fresh blinding vector. We need not charge
the two roles separately. The public cover can include irrelevant keys. -/

namespace DeviceBinding.BbsDate.Config.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
    (w : Witness BLSScalar BlsG1 U N)

theorem one_coordinate (j : Fin N) (u : BLSScalar) :
    Pr{let r ← $ᵗ (Coins N)}[r j = u] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  let row : (Fin N → BLSScalar) →ₗ[BLSScalar] BLSScalar := LinearMap.proj j
  have hn : row (fun _ => 1) ≠ 0 := one_ne_zero
  have h := Pseudonym.uniform_linear_fiber_le row (fun _ => 1) hn u
  rw [ZMod.card] at h
  exact h

theorem point_le (j : Fin N) (y : BlsG1) :
    Pr{let r ← $ᵗ (Coins N)}[p.actual w r j = y] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ t, p.actual w t j = y
  · obtain ⟨t,rfl⟩ := h
    exact (prEvent_mono _ _ (fun r => r j = t j) (fun r eq => p.actual_at w r t j eq)).trans
      (one_coordinate j _)
  exact (prEvent_eq_zero_of_forall_not _ _ (fun r hr => h ⟨r,hr⟩)).trans_le zero_le

theorem cell_le (a : Addresses) :
    Pr{let r ← $ᵗ (Coins N)}[p.Names a (p.actual w r C.date.position)] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  by_cases h : p.InScope a
  · obtain ⟨v,hv⟩ := h
    exact (prEvent_mono _ _ (fun r => p.actual w r C.date.position = v)
      (fun r hr => (p.identifies hr hv).2.1)).trans (p.point_le w _ _)
  exact (prEvent_eq_zero_of_forall_not _ _ (fun _ hr => h ⟨_,hr⟩)).trans_le zero_le

theorem prior_le (σ : Table) {prior : Finset Addresses} (cover : p.Covers σ prior) :
    Pr{let r ← $ᵗ (Coins N)}[¬ p.Clear σ (p.actual w r C.date.position)] ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  classical
  rw [div_eq_mul_inv]
  refine (prEvent_mono _ _ (fun r => ∃ a ∈ prior, p.Names a (p.actual w r C.date.position)) ?_).trans
    (prEvent_exists_finset_le_card_mul _ _ _ (fun a _ => p.cell_le w a))
  intro r hit
  by_contra miss
  apply hit
  intro k hk
  by_cases empty : σ k = none
  · exact empty
  · exact False.elim (miss ⟨k,cover k ⟨_,hk⟩ (Option.isSome_iff_ne_none.mpr empty),hk⟩)

theorem identities_le :
    Pr{let r ← $ᵗ (Coins N)}[¬ ∀ i, p.actual w r i ≠ 0] ≤ (N : ℝ≥0∞) / blsOrder := by
  classical
  rw [div_eq_mul_inv]
  refine (prEvent_mono _ _ (fun r => ∃ i ∈ (Finset.univ : Finset (Fin N)), p.actual w r i = 0)
     (fun r h => ?_)).trans ?_
  · by_contra hn
    exact h (fun i hi => hn ⟨i,Finset.mem_univ _,hi⟩)
  · simpa only [Finset.card_univ,Fintype.card_fin] using
      prEvent_exists_finset_le_card_mul Finset.univ ($ᵗ (Coins N))
        (fun i r => p.actual w r i = 0) (fun i _ => p.point_le w i 0)

end DeviceBinding.BbsDate.Config.Single
