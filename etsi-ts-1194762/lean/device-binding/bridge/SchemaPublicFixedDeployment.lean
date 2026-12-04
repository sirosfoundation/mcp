-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import RegisteredSchemaFixedKey
import SchemaPublicSourceAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd Socket AcceptedTranscript

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce PairingTarget Bls Tom E2 SourceGT : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]

/-- Supply the public deployment from the fixed registered scalar and signer.
    The configured reader family supplies the source binding on each named
    request. Its issuer key and routine are those of the fixed issuer. -/
def PublicSchemaSourceDeployment.ofFixedKey
    (setup : SchemaRegistrationInput base template)
    (sourceFamily : ∀ d a, ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (setup.withDigest d).request Nonce Unit PairingTarget)
    (credentials : List FullEnvelopeCredentialConfig)
    (fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L)
    (binding : ∀ d a, (sourceFamily d a).OriginalSourceBinding (profile := profile) credentials fixed)
    {bp2 : BlsG2} (key : RegisteredBbsPrivateKey bp2 base.scope.issuerKey)
    (sign : BLSScalar → BLSScalar → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
    (keyLaw : ∀ d a, (sourceFamily d a).keyGen = pure ())
    (pairingBase : ∀ d a, (sourceFamily d a).bp2 = bp2)
    (scalar : ∀ d a, ((sourceFamily d a).key ()).scalar = key.scalar)
    (signingRoutine : ∀ d a, (sourceFamily d a).sign = fun _ => sign key.scalar (a : BLSScalar)) :
    PublicSchemaSourceDeployment (profile := profile) setup sourceFamily credentials fixed where
  binding := binding
  keyLaw d a := (keyLaw d a).trans (keyLaw 0 0).symm
  secretKey d a
    | () => (scalar d a).trans (scalar 0 0).symm
  registeredKey d a
    | () => by
      change octets (encodeBlsG2Point
        ((((sourceFamily d a).key ()).scalar • (sourceFamily d a).bp2 : BlsG2).val)) = _
      rw [scalar, pairingBase]
      exact key.encoded
  honestSign a _ := sign key.scalar (a : BLSScalar)
  signingRoutine := signingRoutine

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.PublicSchemaSourceDeployment.ofFixedKey
