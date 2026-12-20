-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FourWalletRetryBudget

/-! # A uniform retry and verification guarantee for a registered four-entry wallet

We assume a deterministic bound on the number of salts that give unusable
digests on each registered frame. The bound is uniform across credentials,
openings and the mixed oracle cache.
-/

namespace DeviceBinding.AcceptedTranscript.G1.FourWalletRetry

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024

variable {base : BbsEphRequest 4 6 6} {date : DateRangePortConfig 6}
variable {pm : PolynomialPseudonymPortConfig 6 1} {ctx : RegisteredFrameContext base date pm}

/-- For each nonidentity commitment vector and Tom vector, at most half
the 32-byte salts on the registered frame give a zero P-256 representative.
This is a fixed-digest assumption, with no independent-oracle hypothesis. -/
def DigestBound (ctx : RegisteredFrameContext base date pm) (digest : ByteArray → BindingDigest) : Prop :=
  ∀ (D : Fin 6 → BlsG1), (∀ j, D j ≠ 0) →
    ∀ (T : Fin 4 → TomPoint) (msg : DeviceSignatureSalt → ByteArray),
      (∀ s, frameDeviceMessage (ctx.deviceMessageFields D T s) = some (msg s)) →
      (Finset.univ.filter fun s => deviceSignatureRepresentative (digest (msg s)) = 0).card ≤ 2 ^ 255

/-- Turn the static count into a probability for the salt drawn by the signer. -/
theorem mass_le {digest : ByteArray → BindingDigest} (bound : DigestBound ctx digest)
    (D : Fin 6 → BlsG1) (clean : ∀ j, D j ≠ 0) (T : Fin 4 → TomPoint)
    (msg : DeviceSignatureSalt → ByteArray)
    (framed : ∀ s, frameDeviceMessage (ctx.deviceMessageFields D T s) = some (msg s)) :
    zeroRepresentativeMass msg digest ≤ 1 / 2 := by
  rw [zeroRepresentativeMass, SampleableType.prEvent_uniformSample, Fintype.card_fin]
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr (bound D clean T msg framed)) _).trans ?_
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div]

variable (pub : PublicParameters ctx 6) (w : PrivateCredential 6)

/-- The signer bound holds simultaneously for every clean preparation and
every Tom blinding. Registration's frame size proof discharges framing
totality, so the digest condition cannot hold by framing failure. -/
theorem retry (r : Fin 6 → BLSScalar) (D : Fin 6 → BlsG1) (clean : ∀ j, D j ≠ 0)
    (cap : pub.deviceCap = 128) (digest : DigestBound ctx pub.digest) :
    signerTailBound (pub.holder w r D) signerTail := by
  intro rho
  let c := pub.pointContext D
  let T := SharedBitLocalPrivacy.tomValues c (pub.holder w r D).deviceWitness rho
  let α := zeroRepresentativeMass (c.message T) pub.digest
  change (α + SignatureRetry.chordBudget * (1 - α)) ^ pub.deviceCap ≤ signerTail
  rw [cap]
  exact signerTail_le (mass_le digest D clean
    (T ∘ Fin.cast (ctx.deviceContext_length D pub.deviceCap pub.transferSets pub.digest).symm)
    (c.message T) (fun s =>
      (ctx.deviceContext_message_total D pub.deviceCap pub.transferSets pub.digest le_rfl T s).1))

/-- The device has four registered commitments on every preparation. No
semantics of the date or pseudonym witness enter this arithmetic bound. -/
theorem holder_budget (r : Fin 6 → BLSScalar) (D : Fin 6 → BlsG1)
    (cfg : base.transfer = ⟨128,2,112,8⟩) (sets : pub.transferSets = 32) :
    (pub.holder w r D).abortLoss signerTail + bbsAttemptSamplerLoss 6 6 ≤ budget := by
  unfold FourEntryHolderConfig.abortLoss
  have count : (pub.holder w r D).deviceContext.stmt.commitments.length = 4 :=
    ctx.deviceContext_length D pub.deviceCap pub.transferSets pub.digest
  have nsets : (pub.holder w r D).deviceContext.sets = 32 := sets
  rw [count, nsets, cfg]
  exact abort_and_sampler_le

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]

/-- The failure bound from an empty mixed cache covers initial preparation,
all aborts and rejection of the actual returned bytes.
This applies to any BBS retry count, including one retry. -/
theorem wallet_failure_le (x : BLSScalar)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (valid : pub.admitted w x)
    (registration : ∀ r, let D := (pub.issued w r).core.points base.pedersen
      (∀ j, D j ≠ 0) → registrationAtLimbCount (h := pub.holder w r D) (base := base)
        (ctx.deviceContext_length D _ _ _) ctx pub.bp₂ pub.digest)
    (cfg : base.transfer = ⟨128,2,112,8⟩) (cap : pub.deviceCap = 128)
    (sets : pub.transferSets = 32) (digest : DigestBound ctx pub.digest) :
    Pr{let b ← (pub.wallet w >>= verifyWalletObservation ctx pub.bp₂ pub.digest pairing)}[b = false] ≤
      (2 ^ 123 : ℝ≥0∞)⁻¹ := by
  refine (pub.walletCompleteness w x pairing raw valid budget (fun _ => signerTail)
    registration (fun r clean => retry pub w r _ clean cap digest)
    (fun r _ => holder_budget pub w r _ cfg sets)).trans ?_
  simpa only [Nat.cast_ofNat] using total_le

end DeviceBinding.AcceptedTranscript.G1.FourWalletRetry
