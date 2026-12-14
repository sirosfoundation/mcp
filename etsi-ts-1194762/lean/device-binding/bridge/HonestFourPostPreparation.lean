-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1RegisteredDateTape

namespace DeviceBinding.AcceptedTranscript.G2
open BbsVectorPrivacy CanonicalFourSlot OracleComp OracleSpec Socket ENNReal G1

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000
variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig}
variable [AddCommGroup Tom] [Module TomScalar Tom]
variable (h : FourEntryHolderConfig L N U k Tom cfg)

/-- Only the BBS retry term depends directly on the given challenge cache.
The signer allowance can still depend on the fixed public digest. -/
noncomputable def remainingLoss (signerTail : ℝ≥0∞) : ℝ≥0∞ :=
    pseudonymWideMaskLoss + (signerTail +
    (((h.deviceContext.stmt.commitments.length * cfg.reps : Nat) : ℝ≥0∞) * transferMaskLoss cfg) ^
      h.deviceContext.sets)

/-- A bound for the actual wide BBS and DATE tapes, PM and shared-bit device.
No independent or fresh challenge is assumed at an occupied address. -/
theorem registeredReal_abort_any (start : h.Cache)
    (x : BLSScalar) (admitted : h.Admitted x) (signerTail : ℝ≥0∞)
    (hDigest : ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
      let T := SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho
      let α := zeroRepresentativeMass (h.deviceContext.message T) h.deviceContext.digest
      (α + SignatureRetry.chordBudget * (1 - α)) ^ h.deviceContext.cap ≤ signerTail) :
    Pr{let z ← (registeredReal h).run start}[z.1 = none] ≤
      Pr{let z ← h.bbsWideStage.run start}[z.1 = none] + remainingLoss h signerTail := by
  rw [registeredReal_eq_fourStages]
  unfold remainingLoss
  refine fourStages_abort_le _ _ _ _ _ _ _ _ le_rfl ?_ ?_
  · intro _ _ _ _ cache _
    exact registeredPseudonymWideMask_abort_le h.pseudonymCfg h.request.pedersen h.pseudonymStatement
      h.pseudonymOpenings admitted.pseudonym cache
  · intro _ _ _ _ _ _ _ cache _
    exact h.deviceStage_abort_le cache admitted.device.limbed signerTail (fun rho =>
      (SharedBitLocalPrivacy.cappedRetryFailure_le h.deviceContext h.deviceWitness admitted.device.secretNonzero
        (SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho)).trans (hDigest rho))
end DeviceBinding.AcceptedTranscript.G2
