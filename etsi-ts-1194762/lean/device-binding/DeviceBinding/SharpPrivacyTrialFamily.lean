-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyDyadic
import Socket.Credential.AsymptoticLoss

/-! Uniform accounting for the actual capped allowance. Only the number
of sampler trials is bounded here. No running-time or cryptographic
security claim is made for the fixed BBS# profile. -/

namespace DeviceBinding.SharpDate.Privacy.Supplied
open Socket.Credential ENNReal Filter
set_option maxHeartbeats 440000

theorem trial_bound {m c d n : ℕ} (h : m ≤ c * (n + 1)^d) :
    (m + 1)^3 * n ≤ (c + 1)^3 * (n + 1)^(d * 3 + 1) := by
  have one : 1 ≤ (n + 1)^d := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have size : m+1 ≤ (c+1)*(n+1)^d := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add h one
  rw [pow_succ (n+1) (d*3),← mul_assoc,pow_mul (n+1) d 3,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left size _) (Nat.le_succ n)

/-- A polynomially bounded list size permits polynomially many trials
with negligible outer timeout allowance. No inner wallet event is omitted. -/
theorem trial_family {m : ℕ → ℕ} (h : Cslib.PolynomiallyBounded m) :
    Cslib.PolynomiallyBounded (fun n => (m n + 1)^3 * n) ∧
    negligible (fun n => timeoutFee (m n) ((m n + 1)^3 * n)) := by
  constructor
  · obtain ⟨c,d,size⟩ := Cslib.polynomiallyBounded_iff_le.mp h
    exact Cslib.polynomiallyBounded_iff_le.mpr
      ⟨(c+1)^3,d*3+1,fun n => trial_bound (size n)⟩
  · refine negligible_of_eventuallyLE ?_ inverseTwoPow_negligible
    exact Eventually.of_forall fun n => by
      simpa only [one_div] using timeout_dyadic (m n) n

end DeviceBinding.SharpDate.Privacy.Supplied
