-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRegistration

/-! Privacy for one sampled issuer and one attempt by a real signing
client. Assume raw-input coverage for both fixed plans and a uniform
limit on the number of earlier relevant rows. Empty-cache
privacy is exact for all covered inputs. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 350000
set_option maxRecDepth 2048
open ENNReal Session
open Honest (Trial Table)
open Honest.Online (Plan Registration)

namespace Sampled

variable {Raw : Type} (s : Scope) (R : Registration Raw) (i j : Inputs Raw)

private theorem average_bound (f g : BLSScalarˣ → ProbComp Published)
    (m : ℕ) (h : ∀ k, tv (f k) (g k) ≤ rate m) :
    tv (Honest.Online.keys >>= f) (Honest.Online.keys >>= g) ≤ rate m := by
  refine (weighted _ _ _ _ (fun _ => rate m) (fun k _ => h k)).trans ?_
  rw [same,zero_add]
  exact average_le _ _ fun _ _ => le_rfl

variable [DecidableEq Address]

theorem sampled_privacy (m : ℕ)
    (enough : ∀ p, R.Installed p → good s R i p ∧ limited s m p) :
    tv (real s R i) (simulated s R) ≤ rate m := by
  rw [real_law,simulated_law]
  apply average_bound
  intro k
  obtain ⟨ok,cap⟩ := enough _ (R.installed k)
  exact per_key s R i m k ok cap

theorem sampled_two (m : ℕ)
    (enough : ∀ p, R.Installed p → good s R i p ∧ good s R j p ∧ limited s m p) :
    tv (real s R i) (real s R j) ≤ rate m := by
  rw [real_law,real_law]
  apply average_bound
  intro k
  obtain ⟨ok,ok',cap⟩ := enough _ (R.installed k)
  exact per_key_two s R i j m k ok ok' cap

omit [DecidableEq Address] in
theorem rate_zero : rate 0 = 0 := by
  unfold rate
  rw [Nat.cast_zero]
  exact ENNReal.zero_div

theorem fresh (ok : ∀ p, R.Installed p → good s R i p)
    (empty : ∀ p, R.Installed p → s.prior p = fun _ => none) :
    real s R i =ᵈ simulated s R := by
  have E := sampled_privacy s R i 0 fun p hp =>
    ⟨ok p hp,empty_limit s p (empty p hp)⟩
  exact eq_of_zero (E.trans_eq rate_zero)

theorem fresh_two (ok : ∀ p, R.Installed p → good s R i p ∧ good s R j p)
    (empty : ∀ p, R.Installed p → s.prior p = fun _ => none) :
    real s R i =ᵈ real s R j :=
  (fresh s R i (fun p hp => (ok p hp).1) empty).trans
    (fresh s R j (fun p hp => (ok p hp).2) empty).symm

end Sampled

end DeviceBinding.SharpDate.Privacy
