-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpShowResources

/-! The adaptive cost charges each earlier cell once per round. Four possible wallet writes enlarge the bound for subsequent rounds. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Socket.Credential.Exposure (reads charge)
open Exposure (Steps)
variable {L N D k : ℕ} {S : Type} (a : Steps L N D k S)

noncomputable def price (n : ℕ) :=
  charge (fun j => (j : ℝ≥0∞) / blsOrder) 4 a n

theorem ceiling (n q : ℕ) (cap : ∀ r ∈ a, r.queries ≤ q) :
    price a n ≤
      ((a.length * (n + q) + (4+q) * a.length.choose 2 : ℕ) : ℝ≥0∞) / blsOrder := by
  have E := Session.affine_schedule 0 (blsOrder : ℝ≥0∞)⁻¹ 4
    (a.map Socket.Credential.Exposure.Round.install) n q (by
      intro r hr
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
      exact cap _ hy)
  simpa only [price,charge,zero_add,List.length_map,mul_zero,div_eq_mul_inv] using E

theorem zeroPrice (n : ℕ) : price (L := L) (N := N) (D := D) (k := k)
    (S := S) [] n = 0 := rfl

end DeviceBinding.SharpVec.WithPm.OnePass
