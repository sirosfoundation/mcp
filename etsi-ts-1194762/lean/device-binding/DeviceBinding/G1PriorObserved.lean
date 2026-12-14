-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1PriorWallet

/-! Preserve an observed random prefix in the one-presentation game.
The same prefix law is used on both sides, before drawing wallet coins.
The history can include the full incoming cache and the observer's state. -/
namespace DeviceBinding.AcceptedTranscript.G1.PublicParameters

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000

variable {L N U k limbs : Nat} {base : BbsEphRequest limbs N L}
variable {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable {ctx : RegisteredFrameContext base date pm} (pub : PublicParameters ctx U)

/-- A bound for the joint view of the history and one subsequent wallet
output. The scalar and device budgets bound occupied addresses on each
realized prefix. The address sets may differ across histories. -/
theorem registeredFourEntryPrivacyWithHistory {History : Type}
    (w : PrivateCredential L) (x : BLSScalar)
    (disclosed : pub.disclosedMatches w) (nym : pub.nymMatches w) (admission : pub.admitted w x)
    (hHT : tomHT ≠ 0) (hEntries : 0 < limbs * base.transfer.reps)
    (history : ProbComp History) (start : History → MixedTable limbs base.transfer)
    (qScalar qDevice : Nat)
    (budget : ∀ h ∈ support history, ∃ prior : PriorAddresses, prior.Covers (start h) ∧
      prior.bbs.card + prior.date.card + prior.nym.card ≤ qScalar ∧ prior.device.length ≤ qDevice) :
    viewDistance (history >>= fun h => Prod.mk h <$> pub.walletAfter (start h) w)
      (history >>= fun h => Prod.mk h <$> pub.simulatorAfter (start h) x) ≤
    preparationSamplerLoss N + (pub.stageLoss +
      ((qScalar : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹ +
        ((qDevice : ℝ≥0∞) / ((p256Order - 5 : Nat) : ℝ≥0∞) +
          pub.deviceCap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞))))) := by
  refine (continue_tv history history _ _ 0 _ (le_of_eq (viewDistance_same history)) ?_).trans_eq
    (zero_add _)
  intro h hh
  obtain ⟨prior, cover, scalar, device⟩ := budget h hh
  refine ((project_tv (Prod.mk h) _ _).trans
    (pub.registeredFourEntryPrivacyAfter w x disclosed nym admission hHT hEntries
      (start h) prior cover)).trans ?_
  unfold priorStageLoss
  gcongr

end DeviceBinding.AcceptedTranscript.G1.PublicParameters
