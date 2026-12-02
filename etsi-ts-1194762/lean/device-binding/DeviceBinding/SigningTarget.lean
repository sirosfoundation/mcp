-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ExecutableCompact
import DeviceBinding.SigningGame

/-! # The signature from a compatible pair at the original signing target

The original typed statement fixes the message. Its first message fixes the
presented P-256 point. The compatible replay gives the second response used
by the fixed extractor. Enrollment identifies the signing game's public key by
its canonical coordinates, and issuance applies to the actual returned limbs.
-/

namespace DeviceBinding

/-- A canonical affine encoding, with a separate value for infinity, identifies a P-256 point. -/
theorem p256CanonicalCoordinates_injective : Function.Injective p256CanonicalCoordinates := by
  intro A B h
  cases A <;> cases B
  · rfl
  · cases h
  · cases h
  · rename_i x y _ x' y' _
    have hxy : (x.val, y.val) = (x'.val, y'.val) := Option.some.inj h
    have hx : x = x' := ZMod.val_injective tomOrder (congrArg Prod.fst hxy)
    have hy : y = y' := ZMod.val_injective tomOrder (congrArg Prod.snd hxy)
    subst x'
    subst y'
    rfl

variable {G1 : Type}

/-- Enrollment identifies the extracted point with the signing game's public key. -/
theorem ParsedDeviceSignatureAt.atEnrolledKey
    {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
    {stmt : PublicStatement G1} {ops : List (BLSScalar × BLSScalar)} {Q K : P256Point}
    {sig : P256Scalar × P256Scalar}
    (h : ParsedDeviceSignatureAt order messageHash stmt ops K sig)
    (hEnroll : p256CanonicalCoordinates Q = some (keyXY stmt.limbBits (ops.map fun op => op.1.val))) :
    let _ : Module P256Scalar P256Point := p256ScalarModule order
    Signing.verificationPoint p256Generator Q (messageHash stmt.message) sig = K ∧
      SignatureValid p256XModOrder p256Generator Q (messageHash stmt.message) sig.1 sig.2 := by
  obtain ⟨Q', _, hCoord, hSig, hPoint⟩ := h
  have hQ : Q' = Q := p256CanonicalCoordinates_injective (hCoord.trans hEnroll.symm)
  subst Q'
  exact ⟨hPoint, hSig⟩

/-- Set the message and nonce point before using the replay's signature. -/
def presentedDeviceClaim {Tom : Type} {profile : Profile} {limbs : Nat} {cfg : TransferConfig}
    (s : DeviceSlotStatement G1 limbs) (π : MixedDeviceProof G1 Tom profile limbs cfg)
    (sig : Signing.Signature P256Scalar) : Signing.Claim P256Scalar P256Point ByteArray :=
  ⟨s.val.message, sig, π.1.1.first.noncePoint⟩

variable {Tom : Type} [AddCommGroup G1] [Module BLSScalar G1] [DecidableEq G1]
  [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Tom]
  {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
  {pg : Socket.PedGens G1} {GT HT : Tom} {profile : Profile} {limbs : Nat} {cfg : TransferConfig}

/-- The issued, non-collision output of the actual mixed extractor verifies at the
original presentation's exact message and nonce point using the enrolled key. -/
theorem mixedDeviceExecutableExt_matchSigningTarget (s : DeviceSlotStatement G1 limbs)
    (π π' : MixedDeviceProof G1 Tom profile limbs cfg) (Q : P256Point)
    (hPair : Socket.CompatPair (mixedDeviceExecutableFS order messageHash pg GT HT profile limbs cfg)
      (mixedDeviceExecutableSlot profile limbs cfg.reps cfg.bc) s π π')
    {ops : List (BLSScalar × BLSScalar)} {sig : Signing.Signature P256Scalar}
    (hResult : mixedDeviceExecutableExt order messageHash pg GT HT profile limbs cfg s π π' = .inl (ops, sig))
    (hIssued : IsDeviceEncoding s.val.limbBits (ops.map fun op => op.1.val))
    (hEnroll : p256CanonicalCoordinates Q = some (keyXY s.val.limbBits (ops.map fun op => op.1.val))) :
    let _ : Module P256Scalar P256Point := p256ScalarModule order
    let claim := presentedDeviceClaim s π sig
    Signing.verificationPoint p256Generator Q (messageHash claim.message) claim.signature = claim.presentedK ∧
      SignatureValid p256XModOrder p256Generator Q (messageHash claim.message) claim.signature.1 claim.signature.2 := by
  have h := mixedDeviceExecutableExt_point_sound s π π' hPair
  rw [hResult] at h
  exact (h.2 hIssued).atEnrolledKey hEnroll

/-- With freshness in the supplied signer log, the issued non-collision output
satisfies the signing game's exact claim at the original presentation's target. -/
theorem mixedDeviceExecutableExt_claimWin (s : DeviceSlotStatement G1 limbs)
    (π π' : MixedDeviceProof G1 Tom profile limbs cfg) (Q : P256Point)
    (hPair : Socket.CompatPair (mixedDeviceExecutableFS order messageHash pg GT HT profile limbs cfg)
      (mixedDeviceExecutableSlot profile limbs cfg.reps cfg.bc) s π π')
    {ops : List (BLSScalar × BLSScalar)} {sig : Signing.Signature P256Scalar}
    (hResult : mixedDeviceExecutableExt order messageHash pg GT HT profile limbs cfg s π π' = .inl (ops, sig))
    (hIssued : IsDeviceEncoding s.val.limbBits (ops.map fun op => op.1.val))
    (hEnroll : p256CanonicalCoordinates Q = some (keyXY s.val.limbBits (ops.map fun op => op.1.val)))
    (log : Signing.Log P256Scalar ByteArray) (hFresh : Signing.Fresh log s.val.message sig) :
    let _ : Module P256Scalar P256Point := p256ScalarModule order
    Signing.ClaimWin p256XModOrder p256Generator Q messageHash log (presentedDeviceClaim s π sig) := by
  obtain ⟨hPoint, hValid⟩ := mixedDeviceExecutableExt_matchSigningTarget s π π' Q hPair hResult hIssued hEnroll
  exact ⟨hPoint, hValid, hFresh⟩

end DeviceBinding
