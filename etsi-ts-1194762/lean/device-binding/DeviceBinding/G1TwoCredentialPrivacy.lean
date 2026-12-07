-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1RegisteredPrivacy

/-! # Two admitted credentials with the same registered public view -/

namespace DeviceBinding.AcceptedTranscript.G1

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal MeasureTheory

variable {L N U k limbs : Nat} {base : BbsEphRequest limbs N L}
variable {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable {ctx : RegisteredFrameContext base date pm} (pub : PublicParameters ctx U)

namespace PublicParameters

/-- A single presentation by either credential, from an empty mixed table, is
within twice the one-wallet simulation loss. The view retains the serialized
output or abort and the complete final table. -/
theorem registeredTwoCredentialPrivacy (w₀ w₁ : PrivateCredential L) (x : BLSScalar)
    (d₀ : pub.disclosedMatches w₀) (n₀ : pub.nymMatches w₀) (a₀ : pub.admitted w₀ x)
    (d₁ : pub.disclosedMatches w₁) (n₁ : pub.nymMatches w₁) (a₁ : pub.admitted w₁ x)
    (hHT : tomHT ≠ 0) (hEntries : 0 < limbs * base.transfer.reps) :
    viewDistance (pub.wallet w₀) (pub.wallet w₁) ≤
      2 * ((N : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ + pub.stageLoss) := by
  let : MeasurableSpace (WireObservation limbs base.transfer) := ⊤
  have left := pub.registeredFourEntryPrivacy w₀ x d₀ n₀ a₀ hHT hEntries
  have right := pub.registeredFourEntryPrivacy w₁ x d₁ n₁ a₁ hHT hEntries
  unfold viewDistance at right
  rw [measureETVDist_comm] at right
  rw [two_mul]
  exact (measureETVDist_triangle (pub.wallet w₀) (pub.simulator x) (pub.wallet w₁)).trans
    (add_le_add left right)

end PublicParameters
end DeviceBinding.AcceptedTranscript.G1
