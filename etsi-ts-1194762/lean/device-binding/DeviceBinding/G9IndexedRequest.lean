-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9SampledSigning

/-! # Public-key-dependent request registration

The point, issuer bytes and the context derived from the entire request
body move together. The registered schema and its full header stay fixed.
The nonce is supplied independently by the original verifier experiment.
-/

namespace DeviceBinding.AcceptedTranscript.G9.Indexed
open Socket OracleComp CanonicalFourSlot

variable {limbs N L k : Nat} (base : BbsEphRequest limbs N L)
  (bp2 : BlsG2)
local notation "Pub" => ConfiguredBbsPublicKey (base.issuerSetup bp2)
variable (requestAt : ConfiguredBbsPublicKey (base.issuerSetup bp2) → AnnexPresentationRequest)

def install (pk : Pub) : BbsEphRequest limbs N L :=
  { base with
    issuer := pk.point
    scope := { base.scope with issuerKey := pk.wire, context := (requestAt pk).context } }

theorem context_eq (pk : Pub) (nonce : ByteArray) :
    let b := atNonce (install base bp2 requestAt pk) nonce
    b.issuer = pk.point ∧ b.scope.issuerKey = pk.wire ∧
    b.scope.context = frameRequestContext (requestAt pk).audience (requestAt pk).body ∧
    b.scope.issuerSchema = base.scope.issuerSchema ∧ b.nonce = nonce ∧
    b.issuerSetup bp2 = base.issuerSetup bp2 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem consistent (key : ConfiguredBbsSigningKey (base.issuerSetup bp2)) (nonce : ByteArray) :
    let b := atNonce (install base bp2 requestAt key.publicKey) nonce
    b.issuer = key.scalar • bp2 ∧ readBlsIssuerKey (bytes b.scope.issuerKey) = some b.issuer ∧
    (b.issuerSetup bp2).domainAt b.issuer = some key.domain ∧
    (b.issuerSetup bp2).provisionKey key.scalar = some key :=
  ⟨rfl,key.publicKey.read_wire,key.domainRead,
    (base.issuerSetup bp2).provisionKey_of_domain key.scalar key.nonidentity key.domainRead⟩

variable (date : DateRangePortConfig N) (pm : PolynomialPseudonymPortConfig N k)
  (digest : ByteArray → BindingDigest)
  (key : ConfiguredBbsSigningKey (base.issuerSetup bp2))
local notation "Output" => RegisteredWireOutput (install base bp2 requestAt key.publicKey) date pm digest

theorem selected (o : Output) :
    o.output.bbs.issuer = key.scalar • bp2 ∧
    o.output.retained.selected.credential.issuerPk = key.publicKey.wire ∧
    o.request.context = (requestAt key.publicKey).context ∧
    o.output.bbs.statement.domain = key.domain := by
  have eq : o.output.configuredPublicKey bp2 = key.publicKey :=
    ConfiguredBbsPublicKey.eq_iff_point.mpr rfl
  exact ⟨o.output.issuer,o.output.retained.credentialMatch.issuer,o.registration.context,
    congrArg ConfiguredBbsPublicKey.domain eq⟩

end DeviceBinding.AcceptedTranscript.G9.Indexed
