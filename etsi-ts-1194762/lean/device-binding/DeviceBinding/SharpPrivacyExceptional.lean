-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacySampled

/-! The two real plans and the common public rules are fixed before
sampling. Charge failure of any required raw or cache premises only
once per sampled registration. There is no resampling of bad issuers. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 280000
set_option maxRecDepth 2048
open ENNReal Session
open Honest (Trial Table)
open Honest.Online (Plan Registration)

namespace Sampled
variable {Raw : Type} (s : Scope) (R : Registration Raw) (i j : Inputs Raw)

private theorem average_except {A : Type} (draw : ProbComp A) (f g : A → ProbComp Published)
    (eps : ℝ≥0∞) (ok : A → Prop) (h : ∀ k, ok k → tv (f k) (g k) ≤ eps) :
    tv (draw >>= f) (draw >>= g) ≤
      Pr{let k ← draw}[¬ok k] +
        eps * Pr{let k ← draw}[ok k] := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace Published := ⊤
  let bad : Set A := {k | ¬ok k}
  have E := measureETVDist_bind_bind_le_of_bad draw f g
    Measurable.of_discrete Measurable.of_discrete (bad := bad) MeasurableSet.of_discrete
    (eps) (ae_evalDist_of_forall_mem_support draw
      (fun k _ hk => h k (not_not.mp hk)))
  have complement : badᶜ = {k | ok k} := by
    ext k
    exact not_not
  rw [complement] at E
  unfold bad at E
  rw [← prEvent_eq_evalDist_of_discrete draw (fun k => ¬ok k),
    ← prEvent_eq_evalDist_of_discrete draw ok] at E
  exact E

variable [DecidableEq Address]

theorem sampled_except (m : ℕ) :
    let ok := fun k => good s R i (R.parameters k) ∧ limited s m (R.parameters k)
    tv (real s R i) (simulated s R) ≤
      Pr{let k ← Honest.Online.keys}[¬ok k] +
        rate m * Pr{let k ← Honest.Online.keys}[ok k] := by
  dsimp only
  rw [real_law,simulated_law]
  exact average_except Honest.Online.keys (realAt s R i)
    (fun k => simulateAt s R (R.parameters k).issuer) (rate m)
    (fun k => good s R i (R.parameters k) ∧ limited s m (R.parameters k))
    (fun k h => per_key s R i m k h.1 h.2)

theorem sampled_two_except (m : ℕ) :
    let ok := fun k => good s R i (R.parameters k) ∧ good s R j (R.parameters k) ∧
        limited s m (R.parameters k)
    tv (real s R i) (real s R j) ≤
      Pr{let k ← Honest.Online.keys}[¬ok k] +
        rate m * Pr{let k ← Honest.Online.keys}[ok k] := by
  dsimp only
  rw [real_law,real_law]
  exact average_except Honest.Online.keys (realAt s R i) (realAt s R j) (rate m)
    (fun k => good s R i (R.parameters k) ∧ good s R j (R.parameters k) ∧
        limited s m (R.parameters k))
    (fun k h => per_key_two s R i j m k h.1 h.2.1 h.2.2)


end Sampled

end DeviceBinding.SharpDate.Privacy
