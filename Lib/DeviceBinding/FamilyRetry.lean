-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SignatureRetry
import Socket.Credential.FamilyPaid
import Socket.Credential.AdaptiveSession

/-! The exact public simulation timeout from a constant per-attempt price.
Only the number of attempts is counted. Internal aborts are ordinary data. -/

namespace DeviceBinding.FamilyRetry
open Socket Socket.Credential OracleComp OracleSpec
open ENNReal Session SignatureRetry MeasureTheory
set_option maxHeartbeats 850000
variable {A : Type} (once : ProbComp (Option A)) (real : ProbComp A)
    (price : ℝ≥0∞) (h : Screen.Paid real once price)
include h
theorem rejected : failureMass once = 1 - price := by
  have E := h (fun u => u ≠ none) (fun hn => hn rfl)
  simp at E
  rw [← E,← prEvent_not_eq_one_sub]
  exact prEvent_congr _ _ _ (fun _ => not_not.symm)

theorem timeout (t : ℕ) :
    Pr{let z ← cappedDeviceSignature once t}[z = none] = (1 - price)^t :=
  (capped_failureMass once t).trans
    (congrArg (fun u => u ^ t) (rejected once real price h))

variable (posPrice : price ≠ 0) (bounded : price ≤ 1) (finite : price ≠ ∞)
include bounded

theorem expected :
    (∑' t : ℕ, Pr{let z ← cappedDeviceSignature once t}[z = none]) =
      price⁻¹ := by
  simp_rw [timeout once real price h]
  rw [ENNReal.tsum_geometric,ENNReal.sub_sub_cancel ENNReal.one_ne_top (bounded)]

local instance : MeasurableSpace (Option A) := ⊤

include posPrice finite

theorem first_success : eventual once = 𝒟[some <$> real] := by
  ext s hs
  rw [eventual_eq_conditional,rejected once real price h,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (bounded),smul_apply,smul_eq_mul,
    accepted,Measure.restrict_apply hs]
  let test := fun z : Option A => z ∈ s ∩ ({none} : Set (Option A))ᶜ
  change (price)⁻¹ * 𝒟[once] {z | test z} = 𝒟[some <$> real] {z | z ∈ s}
  rw [← prEvent_eq_evalDist_of_discrete once test,
    ← prEvent_eq_evalDist_of_discrete _ (fun z => z ∈ s),h test (fun a => a.2 rfl),
    ← mul_assoc,ENNReal.inv_mul_cancel (posPrice) (finite),
    one_mul,prEvent_map]
  apply prEvent_congr
  exact fun _ => ⟨fun a => a.1,fun a => ⟨a,by simp⟩⟩

theorem capped_tv (t : ℕ) :
    tv (cappedDeviceSignature once t) (some <$> real) = (1 - price)^t := by
  have pos : failureMass once < 1 := by
    rw [rejected once real price h]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (posPrice)
  change (𝒟[cappedDeviceSignature once t]).statEDist (𝒟[some <$> real]) = _
  rw [← first_success once real price h posPrice bounded finite,capped_eventual_tv once pos,
    rejected once real price h]

end DeviceBinding.FamilyRetry
