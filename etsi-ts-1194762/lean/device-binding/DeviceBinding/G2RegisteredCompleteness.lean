-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2FrameBounds
import DeviceBinding.G2VerificationProbability

/-! # Four-entry completeness at the wire-size limits of the registered verifier -/

namespace DeviceBinding.AcceptedTranscript.G2

open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

variable {L N U k : Nat} {cfg : TransferConfig}
variable (h : FourEntryHolderConfig L N U k TomPoint cfg)
variable {base : BbsEphRequest h.deviceContext.stmt.commitments.length N L}
variable (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (bp2 : BlsG2) (digest : ByteArray → BindingDigest)
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

theorem holderWireBounds_of_disclosureWidth (reg : HolderRegistration h ctx bp2 digest)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) : HolderWireBounds h ctx := by
  intro words challenge digits nym proof eph _ _ fits
  have count : N ≤ L := (h.plan.count.trans_eq reg.hiddenCount).trans (Nat.sub_le L _)
  exact ctx.presentation_frameBounds words challenge digits nym proof eph raw count reg.validTransfer fits

/-- All successful wide-sampler returns pass the original byte verifier; on a fresh
cache the failure probability is bounded in the very same experiment. -/
theorem registeredFourEntryCompleteness
    (reg : HolderRegistration h ctx bp2 digest) (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096)
    (x : BLSScalar) (admitted : h.Admitted x) (signerTail : ℝ≥0∞)
    (hDigest : ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
      let T := SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho
      let α := zeroRepresentativeMass (h.deviceContext.message T) h.deviceContext.digest
      (α + SignatureRetry.chordBudget * (1 - α)) ^ h.deviceContext.cap ≤ signerTail) :
    (∀ start finish : h.Cache, ∀ a : h.Output,
      (some a,finish) ∈ support ((fourEntryHolderWideBbs h).run start) →
      verifyFramedOutput h ctx bp2 digest pairing a finish = pure (true,finish)) ∧
    Pr{let z ← checkReturned ((fourEntryHolderWideBbs h).run (fun _ => none)) (verifyFramedOutput h ctx bp2 digest pairing)}[z.1 = false] ≤
      h.abortLoss signerTail + bbsAttemptSamplerLoss U N := by
  have widths := holderWireBounds_of_disclosureWidth h ctx bp2 digest reg raw
  constructor
  · intro start finish a supported
    exact verifyFramedOutput_on_return h ctx bp2 digest pairing reg widths x admitted start finish a
      (fourEntryHolderWideBbs_support_subset h start supported)
  · exact fourEntryWideVerification_failure_le h ctx bp2 digest pairing reg widths x admitted signerTail hDigest

end DeviceBinding.AcceptedTranscript.G2
