-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyAlphabet
import DeviceBinding.SignatureRetry
import Socket.Credential.AdaptiveSession

/-! Independent public trials. Repeat only an outer simulation timeout.
An inner abort belongs to the target law and terminates the search.
This counts simulator trials, without pricing computation inside them. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 440000
set_option maxRecDepth 8192
open ENNReal Session

namespace Alphabet

variable (book : Finset FieldWord)

theorem positive_price : price book ≠ 0 :=
  ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))

theorem finite_price : price book ≠ ∞ :=
  ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero book.card))

theorem bounded_price : price book ≤ 1 := by
  apply ENNReal.inv_le_one.mpr
  apply one_le_pow₀
  exact_mod_cast Nat.succ_pos book.card

variable {A : Type} (once : ProbComp (Option A)) (real : ProbComp A)
open SignatureRetry MeasureTheory

def Exact : Prop :=
  ∀ E : Option A → Prop, ¬ E none →
    Pr{let z ← once}[E z] = price book * Pr{let z ← real}[E (some z)]

variable (h : Exact book once real)
include h

theorem rejected : failureMass once = 1 - price book := by
  have E := h (fun u => u ≠ none) (fun hn => hn rfl)
  simp at E
  rw [← E,← prEvent_not_eq_one_sub]
  exact prEvent_congr _ _ _ (fun _ => not_not.symm)

theorem timeout (t : ℕ) :
    Pr{let z ← cappedDeviceSignature once t}[z = none] = (1 - price book)^t :=
  (capped_failureMass once t).trans
    (congrArg (fun u => u ^ t) (rejected book once real h))

theorem expected :
    (∑' t : ℕ, Pr{let z ← cappedDeviceSignature once t}[z = none]) =
      ((book.card + 1 : ℕ) : ℝ≥0∞)^3 := by
  simp_rw [timeout book once real h]
  rw [ENNReal.tsum_geometric,ENNReal.sub_sub_cancel ENNReal.one_ne_top (bounded_price book),
    price,inv_inv]

local instance : MeasurableSpace (Option A) := ⊤

theorem first_success : eventual once = 𝒟[some <$> real] := by
  ext s hs
  rw [eventual_eq_conditional,rejected book once real h,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (bounded_price book),smul_apply,smul_eq_mul,
    accepted,Measure.restrict_apply hs]
  let test := fun z : Option A => z ∈ s ∩ ({none} : Set (Option A))ᶜ
  change (price book)⁻¹ * 𝒟[once] {z | test z} = 𝒟[some <$> real] {z | z ∈ s}
  rw [← prEvent_eq_evalDist_of_discrete once test,
    ← prEvent_eq_evalDist_of_discrete _ (fun z => z ∈ s),h test (fun a => a.2 rfl),
    ← mul_assoc,ENNReal.inv_mul_cancel (positive_price book) (finite_price book),
    one_mul,prEvent_map]
  apply prEvent_congr
  exact fun _ => ⟨fun a => a.1,fun a => ⟨a,by simp⟩⟩

theorem capped_tv (t : ℕ) :
    tv (cappedDeviceSignature once t) (some <$> real) = (1 - price book)^t := by
  have pos : failureMass once < 1 := by
    rw [rejected book once real h]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (positive_price book)
  change (𝒟[cappedDeviceSignature once t]).statEDist (𝒟[some <$> real]) = _
  rw [← first_success book once real h,capped_eventual_tv once pos,
    rejected book once real h]

end Alphabet
end DeviceBinding.SharpDate.Privacy
