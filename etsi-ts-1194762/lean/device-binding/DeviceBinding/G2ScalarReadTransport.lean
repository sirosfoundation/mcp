-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2RegisteredWire
import DeviceBinding.G9OriginalUnforge

/-! # The registered verifier keys and checks for honest scalar proof words -/

namespace DeviceBinding.AcceptedTranscript.G2

open G9 CanonicalFourSlot

set_option exponentiation.threshold 1024

variable {limbs coreCount L k : Nat}
variable {base : BbsEphRequest limbs coreCount L}
variable {date : DateRangePortConfig coreCount} {pm : PolynomialPseudonymPortConfig coreCount k}
variable {digest : ByteArray → BindingDigest}
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile} (messageHash : ByteArray → P256Scalar)
variable (o : RegisteredWireOutput base date pm digest)

local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)
local notation "V" => registeredScalarPorts base pairing bp2 O W date pm (originalScalarReads base date pm digest)
local notation "D" => runtimeDevicePort base O
local notation "keyAt" => keys (deviceCodec base) V D
local notation "checkAt" => nativeCheckAt (profile := profile) (deviceCodec base) V D p256_order_annihilates
  messageHash base.pedersen tomGT tomHT

/-- After readback, the original BBS slot uses the generated response words and the actual
    nonce-bound header in both its lookup key and its compact check. -/
theorem bbsSlot_transport (nonce : ByteArray) (statement : BbsPortStatement L coreCount)
    (proof : Agm.Bbs.Proof BLSScalar) (sameNonce : o.request.nonce = nonce)
    (sameStatement : BbsPortStatement.ofNative L coreCount o.output.bbs.statement = statement)
    (sameProof : o.output.bbs.proof = proof) :
    let request := (atNonce base nonce).bbsPortRequest
    let fs := bbsPortFs request (base.pairingData pairing bp2)
    keyAt 0 o = scalarKey 0 (bbsPortPayload request statement (fs.firstMsg statement proof)) ∧
      ∀ c : Nat, checkAt 0 o (.inl c) = fs.accepts statement proof c := by
  dsimp only
  constructor
  · let r := (atNonce base o.request.nonce).bbsPortRequest
    change scalarKey 0 (bbsPortPayload r (BbsPortStatement.ofNative L coreCount o.output.bbs.statement)
      (bbsPortFirstMsg r (BbsPortStatement.ofNative L coreCount o.output.bbs.statement) o.output.bbs.proof)) = _
    have headers : r = (atNonce base nonce).bbsPortRequest :=
      congrArg (fun n => (atNonce base n).bbsPortRequest) sameNonce
    rw [headers, sameStatement, sameProof]
    rfl
  · intro c
    let r := (atNonce base o.request.nonce).bbsPortRequest
    change (bbsPortFs r (base.pairingData pairing bp2)).accepts
      (BbsPortStatement.ofNative L coreCount o.output.bbs.statement) o.output.bbs.proof c = _
    have headers : r = (atNonce base nonce).bbsPortRequest :=
      congrArg (fun n => (atNonce base n).bbsPortRequest) sameNonce
    rw [headers, sameStatement, sameProof]

/-- DATE slot 1 checks its proof against the exact generated statement and registered challenge
    payload, including the original envelope digest and nonce. -/
theorem dateSlot_transport (generated : OriginalScalarPlugins k)
    (same : o.scalarResult = generated) :
    let s := generated.dateStatement
    let proof := generated.dateProof
    let fs := date.fs base.pedersen
    keyAt 1 o = scalarKey 1 (date.payload s (fs.firstMsg s proof)) ∧
      ∀ c : Nat, checkAt 1 o (.inl c) = fs.accepts s proof c := by
  dsimp only
  constructor
  · change scalarKey 1 (date.payload o.scalarResult.dateStatement
      ((date.fs base.pedersen).firstMsg o.scalarResult.dateStatement o.scalarResult.dateProof)) = _
    rw [same]
  · intro c
    change (date.fs base.pedersen).accepts o.scalarResult.dateStatement o.scalarResult.dateProof c = _
    rw [same]

/-- PM slot 2 checks its proof against the exact generated pseudonym and ordered commitment
    statement at the registered key. -/
theorem pseudonymSlot_transport (generated : OriginalScalarPlugins k)
    (same : o.scalarResult = generated) :
    let s := generated.pseudonymStatement
    let proof := generated.pseudonymProof
    let fs := pm.fs base.pedersen
    keyAt 2 o = scalarKey 2 (pm.payload s (fs.firstMsg s proof)) ∧
      ∀ c : Nat, checkAt 2 o (.inl c) = fs.accepts s proof c := by
  dsimp only
  constructor
  · change scalarKey 2 (pm.payload o.scalarResult.pseudonymStatement
      ((pm.fs base.pedersen).firstMsg o.scalarResult.pseudonymStatement o.scalarResult.pseudonymProof)) = _
    rw [same]
  · intro c
    change (pm.fs base.pedersen).accepts o.scalarResult.pseudonymStatement o.scalarResult.pseudonymProof c = _
    rw [same]

end DeviceBinding.AcceptedTranscript.G2
