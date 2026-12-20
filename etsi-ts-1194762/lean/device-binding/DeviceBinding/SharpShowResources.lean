-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpAfterSix

/-! Finite reply cover and a deterministic ceiling on retry error. The list is a witness for the visible cache domain, never a secret input to the simulator. -/

namespace DeviceBinding.SharpVec.WithPm.Exposure
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Socket.Credential.Exposure (reads charge Round)
theorem finiteBook {H : Type} (t : Cache H FieldWord) (l : List H)
    (covers : ∀ j, (t j).isSome → j ∈ l) :
    book t = (l.filterMap t).toFinset := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hv).2
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨j,covers j (by simp [hj]),hj⟩)
  · intro hv
    obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hv)
    exact saved _ _ _ hj

theorem loss_mono (cap : ℕ) : Monotone (loss cap) := by
  intro i j h
  have le : (((i+1 : ℕ) : ℝ≥0∞)) ≤ ((j+1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_le_succ h
  exact pow_le_pow_left' (tsub_le_tsub_left
    (mul_le_mul' (ENNReal.inv_le_inv.mpr (pow_le_pow_left' le _))
      (ENNReal.inv_le_inv.mpr le)) _) _

theorem worst {L N D k : ℕ} [DecidableEq (Address L N D)] {S : Type}
    (cap n : ℕ) (a : Steps L N D k S) :
    charge (loss cap) 4 a n ≤ (a.length : ℝ≥0∞) * loss cap (n + reads a + 4*a.length) := by
  induction a generalizing n with
  | nil => simp [charge,Session.schedule]
  | cons r a ih =>
    have prev := ih (n+r.queries+4)
    have capEq : n + r.queries + 4 + reads a + 4*a.length =
        n + reads (r :: a) + 4*(r :: a).length := by simp [reads]; omega
    rw [capEq] at prev
    have le : n+r.queries ≤ n + reads (r :: a) + 4*(r :: a).length := by simp [reads]; omega
    refine le_trans (add_le_add (loss_mono cap le) prev) (le_of_eq ?_)
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]

end DeviceBinding.SharpVec.WithPm.Exposure
