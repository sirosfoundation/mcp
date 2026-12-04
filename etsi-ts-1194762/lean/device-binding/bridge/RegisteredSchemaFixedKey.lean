-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import RegisteredSchemaApplication
import DeviceBinding.ConfiguredBbsIssuer

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open AcceptedTranscript OracleComp Socket
open DeviceBinding.SharedShaXmd

/-- The private scalar and its registered public key bytes are fixed before
reading any public schema reply. -/
structure RegisteredBbsPrivateKey (bp2 : BlsG2) (wire : Octets) where
  scalar : BLSScalar
  nonidentity : (scalar • bp2 : BlsG2).val ≠ 0
  encoded : octets (encodeBlsG2Point (scalar • bp2 : BlsG2).val) = wire

namespace RegisteredBbsPrivateKey

variable {limbs n L : Nat} {bp2 : BlsG2} {r : BbsEphRequest limbs n L}

/-- Interpret the fixed secret at the issuer domain furnished by the
request's actual registered XMD reply. -/
def signingKey (fixed : RegisteredBbsPrivateKey bp2 r.scope.issuerKey) (domain : BLSScalar)
    (read : r.hashToScalar bbsDomainDst
      (bbsDomainPayload r.scope.issuerKey (frameCredentialHeader L r.scope.issuerSchema) r.generators) = some domain) :
    ConfiguredBbsSigningKey (r.issuerSetup bp2) :=
  ⟨fixed.scalar, fixed.nonidentity, domain, by
    change r.hashToScalar bbsDomainDst
      (bbsDomainPayload (octets (encodeBlsG2Point (fixed.scalar • bp2 : BlsG2).val))
        (frameCredentialHeader L r.scope.issuerSchema) r.generators) = some domain
    rwa [fixed.encoded]⟩

/-- Use a singleton key law and the one supplied signing routine. The
routine receives the fixed private scalar and the provisioned BBS domain. -/
def issuer (fixed : RegisteredBbsPrivateKey bp2 r.scope.issuerKey) (domain : BLSScalar)
    (read : r.hashToScalar bbsDomainDst
      (bbsDomainPayload r.scope.issuerKey (frameCredentialHeader L r.scope.issuerSchema) r.generators) = some domain)
    (sign : BLSScalar → BLSScalar → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar)) :
    Issuer BLSScalar BlsG1 L :=
  (r.issuerSetup bp2).issuerModel (pure ()) (fun _ => fixed.signingKey domain read)
    (fun _ messages => sign fixed.scalar domain messages)

/-- Every issuing key gives the same private scalar and uses the supplied
signer at the actual domain. -/
theorem issuer_fields (fixed : RegisteredBbsPrivateKey bp2 r.scope.issuerKey) (domain : BLSScalar)
    (read : r.hashToScalar bbsDomainDst
      (bbsDomainPayload r.scope.issuerKey (frameCredentialHeader L r.scope.issuerSchema) r.generators) = some domain)
    (sign : BLSScalar → BLSScalar → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
    (k : (fixed.issuer domain read sign).K) :
    let I := fixed.issuer domain read sign
    I.sk k = fixed.scalar ∧ I.dom (I.pk k) = domain ∧
      ConfiguredBbsPublicKey.wire (I.pk k) = r.scope.issuerKey ∧
      ∀ messages, I.sign k messages = sign fixed.scalar domain messages :=
  ⟨rfl, rfl, fixed.encoded, fun _ => rfl⟩

/-- The registered issuer model is identical after recomputing the
presentation context, at the same provisioned domain. -/
theorem issuer_forRequestContext (fixed : RegisteredBbsPrivateKey bp2 r.scope.issuerKey)
    (domain : BLSScalar)
    (read : r.hashToScalar bbsDomainDst
      (bbsDomainPayload r.scope.issuerKey (frameCredentialHeader L r.scope.issuerSchema) r.generators) = some domain)
    (sign : BLSScalar → BLSScalar → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
    (named : AnnexPresentationRequest) :
    fixed.issuer (r := r.forRequestContext named) domain read sign = fixed.issuer domain read sign := rfl

/-- Reading different SHA replies to name the one registered schema
never changes the issuer model at the same provisioned domain. -/
theorem issuer_schemaReply (fixed : RegisteredBbsPrivateKey bp2 r.scope.issuerKey)
    (domain : BLSScalar)
    (read : r.hashToScalar bbsDomainDst
      (bbsDomainPayload r.scope.issuerKey (frameCredentialHeader L r.scope.issuerSchema) r.generators) = some domain)
    (sign : BLSScalar → BLSScalar → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
    (template : AnnexPresentationRequest) (credential : AnnexCredentialRequest)
    (sha : ByteArray → BindingDigest) :
    let named := template.withSingleSchemaDigest credential (schemaReplyBytes sha r.scope.issuerSchema)
    fixed.issuer (r := r.forRequestContext named) domain read sign = fixed.issuer domain read sign :=
  fixed.issuer_forRequestContext domain read sign _

end RegisteredBbsPrivateKey
end DeviceBinding.SharedShaReplay.AuxiliaryCommon
