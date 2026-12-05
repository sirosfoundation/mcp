-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalAcceptedSource
import DeviceBinding.RegisteredCurveSuite

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open AcceptedTranscript Socket
namespace RegisteredCurves

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
variable {limbs count L : Nat} {base : BbsEphRequest limbs count L} {template : AnnexPresentationRequest}

noncomputable def primitives (base : BbsEphRequest limbs count L)
    (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 issuer : BlsG2) :
    OriginalSourceInterpretation BlsG1 TomSource.Point BlsG2 GT GT L where
  suite := RegisteredCurveSuite.suite pair bp2 base.generators base.pedersen
  decoder := ⟨readBlsG1 false, fun _ _ h => h⟩
  issuer := issuer
  eph := RegisteredCurveSuite.eph
  limbModel := RegisteredCurveSuite.limbModel

variable {Nonce K : Type} [DecidableEq GT]
variable (family : ConfiguredRawFamily base template Nonce K GT) (configs : List FullEnvelopeCredentialConfig)
variable {profile : Profile}

/-- Original setup uses the same BLS point for both plugins and the native
pairing supplied by the registered family. Only registration and key bytes
are checked here, before reading any presentation. -/
def bind (issuer : BlsG2) (scope : FullEnvelopeRegisteredScope base configs)
    (issuerWire : octets (encodeBlsG2Point issuer.val) = base.scope.issuerKey)
    (generators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
      (fun p => p != 0 && p != base.generators.P1)) = true ∧
      (base.generators.Q1 :: List.ofFn base.generators.H).Nodup)
    (request : DeviceRegistrationMatches base.layout.deviceAttribute.bits limbs base.layout.params profile base.transfer) :
    family.OriginalSourceBinding (profile := profile) configs
      (primitives base family.pairing family.bp2 issuer) where
  scope := scope
  bbs := RegisteredCurveSuite.registered family.pairing family.bp2 base issuer issuerWire
  pairing := rfl
  bp2 := rfl
  generators := generators
  device := ⟨base.layout.deviceAttribute.bits, request, (base.pedersen.Y0, base.pedersen.Y1), rfl, rfl⟩
  width := rfl

end RegisteredCurves
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.bind
