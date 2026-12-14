-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1AdaptiveFamily

/-! # Two registered credentials under the same adaptive observer -/

namespace DeviceBinding.AcceptedTranscript.G1.Adaptive.Family

open OracleComp OracleSpec ENNReal MeasureTheory

variable {S R : Type} {limbs L : Nat} {cfg : TransferConfig} (f : Family R limbs L cfg)

/-- Both credentials use the same issuer exponent, base and public request
family. At every reachable request each must match that request's disclosed
scalars and scoped pseudonym. The common simulator is independent of the
choice of credential, including after an observed abort. -/
theorem adaptiveTwoCredentialPrivacy (w₀ w₁ : PrivateCredential L) (x : BLSScalar) (bp : BlsG2)
    (hHT : tomHT ≠ 0) (entries : 0 < limbs * cfg.reps)
    (steps : List (Step S R Visible (Reply limbs cfg))) (state : S) (table : MixedTable limbs cfg)
    (left : OnPath (f.sim x) (f.Eligible w₀ x bp) steps state table)
    (right : OnPath (f.sim x) (f.Eligible w₁ x bp) steps state table)
    (prior : PriorAddresses) (cover : prior.Covers table) :
    viewDistance (run (f.real w₀) steps state table) (run (f.real w₁) steps state table) ≤
      2 * cumulativeLoss steps (scalarCount prior) prior.device.length := by
  let : MeasurableSpace (Result S R Visible (Reply limbs cfg)) := ⊤
  have a := f.adaptivePrivacy w₀ x bp hHT entries steps state table left prior cover
  have b := f.adaptivePrivacy w₁ x bp hHT entries steps state table right prior cover
  unfold viewDistance at b
  rw [measureETVDist_comm] at b
  rw [two_mul]
  exact (measureETVDist_triangle _ (run (f.sim x) steps state table) _).trans (add_le_add a b)

/-- A final randomized observation of the complete trace, including the
observer state and all table snapshots, incurs the same bound. -/
theorem adaptiveTwoCredentialObservation {A : Type}
    (w₀ w₁ : PrivateCredential L) (x : BLSScalar) (bp : BlsG2)
    (hHT : tomHT ≠ 0) (entries : 0 < limbs * cfg.reps)
    (steps : List (Step S R Visible (Reply limbs cfg))) (state : S) (table : MixedTable limbs cfg)
    (left : OnPath (f.sim x) (f.Eligible w₀ x bp) steps state table)
    (right : OnPath (f.sim x) (f.Eligible w₁ x bp) steps state table)
    (prior : PriorAddresses) (cover : prior.Covers table)
    (observe : Result S R Visible (Reply limbs cfg) → ProbComp A) :
    viewDistance (run (f.real w₀) steps state table >>= observe)
      (run (f.real w₁) steps state table >>= observe) ≤
      2 * cumulativeLoss steps (scalarCount prior) prior.device.length := by
  let : MeasurableSpace (Result S R Visible (Reply limbs cfg)) := ⊤
  let : MeasurableSpace A := ⊤
  exact (measureETVDist_bind_le _ _ observe Measurable.of_discrete).trans
    (f.adaptiveTwoCredentialPrivacy w₀ w₁ x bp hHT entries steps state table left right prior cover)

end DeviceBinding.AcceptedTranscript.G1.Adaptive.Family
