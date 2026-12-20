-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmHonest
import DeviceBinding.PMDirectSplit
import DeviceBinding.SharpVecGuard

namespace DeviceBinding.SharpVec.WithPm.Show
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Honest OracleComp OracleSpec ENNReal
variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p) (mask : Pseudonym.Openings BLSScalar k)

open SharpDate.Honest (fee cancellation)
local notation "M" => Pseudonym.Openings BLSScalar k

theorem mask_uniform (count : 1 ≤ k) :
    PMDirect.value pm.scopeScalar <$> ($ᵗ M) =ᵈ ($ᵗ BLSScalar) := by
  rw [map_eq_bind_pure_comp]
  refine (PMDirect.uniform_value count pm.scopeScalar _).trans ?_
  simp only [Function.comp_apply,PMDirect.adjusted]
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun a =>
    EvalDistEq.bind_const ($ᵗ M) (pure a)) ?_
  rw [bind_pure]

theorem mask_exact (count : 1 ≤ k) (nz : pm.scopePoint ≠ 0) :
    Pr{let m ← $ᵗ M}[keepMask pm m = true] = 1 - fee := by
  have E := (mask_uniform pm count).prEvent_eq (fun a => a ≠ 0)
  rw [prEvent_map] at E
  refine (prEvent_congr _ _ _ (fun m => ?_)).trans (E.trans ?_)
  · let s : Pseudonym.Statement BLSScalar BlsG1 k :=
      ⟨pm.scopePoint,pm.scopeScalar,pm.basePoint,0,0⟩
    have e : second pm m = PMDirect.value pm.scopeScalar m • pm.scopePoint :=
      Pseudonym.weighted_sum_eq_polynomial s (fun j => (m j).1)
    rw [keepMask,e,decide_eq_true_iff]
    exact ⟨fun h t => h (by rw [t,zero_smul]), fun h => smul_ne_zero h nz⟩
  · rw [← cancellation 0,← prEvent_not_eq_one_sub]
    simp only [zero_add]

end DeviceBinding.SharpVec.WithPm.Show
