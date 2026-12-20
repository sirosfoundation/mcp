-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergeCell

/-! The cover can depend on the complete prior history. We pay once per cell, before the new blinding vector and the wallet guards. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (i : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p)

theorem marginal (j : Fin N) (u : BLSScalar) :
    Pr{let z ← draws p}[z.rho j = u] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  let row : (Fin N → BLSScalar) →ₗ[BLSScalar] BLSScalar := LinearMap.proj j
  have hn : row (fun _ => 1) ≠ 0 := one_ne_zero
  have law : (fun t => row t.rho) <$> draws p =ᵈ row <$> ($ᵗ (Fin N → BLSScalar)) := by
    simp only [draws,map_bind,map_pure]
    rw [map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun op => ?_
    iterate 5 refine EvalDistEq.trans (EvalDistEq.bind_const _ _) ?_
    exact EvalDistEq.bind_const _ _
  have he := law.prEvent_eq (· = u)
  simp only [prEvent_map] at he
  refine he.trans_le ?_
  simpa only [ZMod.card] using Pseudonym.uniform_linear_fiber_le row (fun _ => 1) hn u

theorem oneCell (hk : 1 ≤ k) (v : Hash L N D) :
    Pr{let z ← draws p}[matchesCell p i hash pm cyclic w z v] ≤
      (blsOrder : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ t, matchesCell p i hash pm cyclic w t v
  · obtain ⟨t,ht⟩ := h
    let j : Fin k := ⟨0,hk⟩
    exact (prEvent_mono _ _ _ (fun z hz =>
      sameBlinding p i hash pm cyclic w z t j v hz ht)).trans
        (marginal p (coordinate p pm j v) _)
  exact (prEvent_eq_zero_of_forall_not _ _ (fun t ht => h ⟨t,ht⟩)).trans_le zero_le

variable (t : Exposure.Tbl L N D)
def contact : Prop :=
  ∃ v, (t v).isSome ∧ matchesCell p i hash pm cyclic w r v

theorem charge (hk : 1 ≤ k) (n : ℕ) (size : CacheSize t n) :
    Pr{let z ← draws p}[contact p i hash pm cyclic w z t] ≤
      (n : ℝ≥0∞) / blsOrder := by
  classical
  obtain ⟨l,len,cov⟩ := size
  have h : l.toFinset.card ≤ n := (List.toFinset_card_le l).trans len
  rw [div_eq_mul_inv]
  refine le_trans ?_ (mul_le_mul' (Nat.cast_le.mpr h) le_rfl)
  refine (prEvent_mono _ _ (fun z => ∃ v ∈ l.toFinset, matchesCell p i hash pm cyclic w z v)
    ?_).trans (prEvent_exists_finset_le_card_mul _ _ _ (fun v _ => oneCell p i hash pm cyclic w hk v))
  rintro z ⟨v,hv,eq⟩
  exact ⟨v,List.mem_toFinset.mpr (cov v hv),eq⟩

end DeviceBinding.SharpVec.WithPm.OnePass
