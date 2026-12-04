-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import SchemaPublicFixedDeployment

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd Socket AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce PairingTarget Bls Tom E2 SourceGT : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget]

/-- The two peripheral scalar slots and the outside veto are fixed on raw
    bytes before the schema and issuer domain replies. -/
structure RawPeripheralPolicy (Nonce : Type) (pg : PedGens BlsG1) where
  scalar : Nonce → Fin 2 → ScalarVerifierPort BbsEphRawPresentation
  plugins : (n : Nonce) → (i : Fin 2) → ScalarPluginPort (scalar n i) pg
  outsideChecks : Nonce → BbsEphRawPresentation → Bool

namespace RawPeripheralPolicy

private def parsedBytes {r : BbsEphRequest limbs coreCount L} (out : BbsEphOutput r) :
    BbsEphRawPresentation :=
  ⟨out.envelope, out.presentation⟩

private def parsedScalar {pg : PedGens BlsG1} (policy : RawPeripheralPolicy Nonce pg)
    (r : BbsEphRequest limbs coreCount L) (n : Nonce) (i : Fin 2) :
    ScalarVerifierPort (BbsEphOutput r) :=
  let port := policy.scalar n i
  ⟨port.Stmt, port.Proof, port.Commit, port.fs, port.statement ∘ parsedBytes,
    port.proof ∘ parsedBytes, port.payload, port.payload_inj⟩

private def parsedPlugin {pg : PedGens BlsG1} (policy : RawPeripheralPolicy Nonce pg)
    (r : BbsEphRequest limbs coreCount L) (n : Nonce) (i : Fin 2) :
    ScalarPluginPort (policy.parsedScalar r n i) pg :=
  let port := policy.plugins n i
  ⟨port.meaning, port.extract, port.sound, port.wire ∘ parsedBytes⟩

private def inertScalar (payload : ByteArray) : ScalarVerifierPort BbsEphRawPresentation where
  Stmt := Unit
  Proof := Nat
  Commit := Unit
  fs := ⟨fun _ _ => true, fun _ _ => (), fun _ c => c⟩
  statement _ := ()
  proof _ := 0
  payload _ _ := payload
  payload_inj := by rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ _; exact ⟨rfl, rfl⟩

private def inertMeaning : Meaning BLSScalar BlsG1 Unit where
  commits _ := []
  iss _ _ := True
  Wit := Unit
  rel _ _ _ := True
  Brk := Empty
  breaks _ bad := nomatch bad

/-- Fixed padding-style scalar slots for the selected test. The supplied
    raw-byte veto still runs. The full source acceptance event retains its
    own additional proof and plugin checks. -/
def withInertScalars (pg : PedGens BlsG1) (pad : Fin 2 → ByteArray)
    (outsideChecks : Nonce → BbsEphRawPresentation → Bool) : RawPeripheralPolicy Nonce pg where
  scalar _ i := inertScalar (pad i)
  plugins _ _ :=
    ⟨inertMeaning, fun _ _ _ => .inl ([], ()), fun _ _ _ _ => ⟨List.Forall₂.nil, fun _ => trivial⟩,
      fun _ => []⟩
  outsideChecks := outsideChecks

end RawPeripheralPolicy

/-- Data fixed before either public reply. A single initial parsed
    presentation supplies the fallback at every provisioned registration. -/
structure FixedSchemaRawSetup (setup : SchemaRegistrationInput base template)
    (Nonce PairingTarget : Type) [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] where
  nonce : Nonce → AnnexVerifierNonce
  seedNonce : AnnexVerifierNonce
  seed : BbsEphOutput (setup.initial.atNonce seedNonce).native
  bp2 : BlsG2
  key : RegisteredBbsPrivateKey bp2 base.scope.issuerKey
  sign : BLSScalar → BLSScalar → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar)
  pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] PairingTarget
  nondegenerate : ∀ point, pairing point bp2 = 0 → point = 0
  peripheral : RawPeripheralPolicy Nonce base.pedersen

namespace FixedSchemaRawSetup

variable {setup : SchemaRegistrationInput base template}
variable (fixed : FixedSchemaRawSetup setup Nonce PairingTarget)

/-- Install the actual named, provisioned registration, transporting the
    one initial parser seed and supplying the one registered private key. -/
noncomputable def family (d : BindingDigest) (a : Nat) :
    ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (setup.withDigest d).request Nonce Unit PairingTarget where
  registration := (setup.withDigest d).registrationAtProvisionedDomain a
  nonce := fixed.nonce
  seed := ⟨fixed.seedNonce, (setup.parserSeeds fixed.seedNonce fixed.seed d a).choose⟩
  bp2 := fixed.bp2
  pairing := fixed.pairing
  nondegenerate := fixed.nondegenerate
  keyGen := pure ()
  key _ := fixed.key.signingKey
    (r := (requestWithProvisionedDomain base a).forRequestContext (setup.withDigest d).request)
    (a : BLSScalar) (requestWithProvisionedDomain_hash base a)
  sign _ := fixed.sign fixed.key.scalar (a : BLSScalar)
  otherScalar n i := fixed.peripheral.parsedScalar _ n i
  otherPlugins n i := fixed.peripheral.parsedPlugin _ n i
  outsideChecks n out := fixed.peripheral.outsideChecks n (RawPeripheralPolicy.parsedBytes out)

theorem seedFields (d : BindingDigest) (a : Nat) :
    (fixed.family d a).seed.2.presentation = fixed.seed.presentation ∧
      (fixed.family d a).seed.2.bbs.statement.domain = (a : BLSScalar) :=
  (setup.parserSeeds fixed.seedNonce fixed.seed d a).choose_spec

theorem sameNonce (d : BindingDigest) (a : Nat) (n : Nonce) :
    (fixed.family d a).nonceBytes n = (fixed.family 0 0).nonceBytes n := by
  simp only [ConfiguredRawFamily.nonceBytes, family]

private theorem issuer_eq (d : BindingDigest) (a : Nat) :
    (fixed.family d a).issuerModel =
      fixed.key.issuer (r := requestWithProvisionedDomain base a) (a : BLSScalar)
        (requestWithProvisionedDomain_hash base a) fixed.sign :=
  fixed.key.issuer_forRequestContext (r := requestWithProvisionedDomain base a)
    (a : BLSScalar) (requestWithProvisionedDomain_hash base a) fixed.sign (setup.withDigest d).request

theorem sameIssuer (d d' : BindingDigest) (a : Nat) :
    (fixed.family d a).issuerModel = (fixed.family d' a).issuerModel :=
  (fixed.issuer_eq d a).trans (fixed.issuer_eq d' a).symm

variable [DecidableEq PairingTarget]

/-- The source layout and primitive identities are properties of the
    registration. Renaming its context and installing the domain callback
    leave every field of that binding unchanged. -/
def sourceBinding {credentials : List FullEnvelopeCredentialConfig}
    {interpretation : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L}
    (binding : (fixed.family 0 0).OriginalSourceBinding (profile := profile) credentials interpretation)
    (d : BindingDigest) (a : Nat) :
    (fixed.family d a).OriginalSourceBinding (profile := profile) credentials interpretation where
  scope := ⟨binding.scope.disclosureCounts, binding.scope.config, binding.scope.selectedAt,
    binding.scope.width, binding.scope.issuer, binding.scope.schema, binding.scope.disclosed,
    binding.scope.committed⟩
  bbs :=
    ⟨(show interpretation.suite.e2Octets interpretation.issuer = base.scope.issuerKey from binding.bbs.key),
      (show interpretation.suite.nativeGenerators = base.generators from binding.bbs.generators),
      (show interpretation.suite.nativePedersen = base.pedersen from binding.bbs.pedersen)⟩
  pairing := binding.pairing
  bp2 := binding.bp2
  generators := binding.generators
  device := (show EphSourceRegistration interpretation.eph profile limbs base.transfer
    base.layout.params base.pedersen from binding.device)
  width := (show binding.device.width = base.layout.deviceAttribute.bits from binding.width)

/-- Use the constructed family in the full-source theorem with just one
    registered source layout and primitive interpretation. The two
    reference replies index the static binding data. -/
noncomputable def sourceDeployment (credentials : List FullEnvelopeCredentialConfig)
    (interpretation : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L)
    (binding : (fixed.family 0 0).OriginalSourceBinding (profile := profile) credentials interpretation) :
    PublicSchemaSourceDeployment (profile := profile) setup fixed.family credentials interpretation :=
  PublicSchemaSourceDeployment.ofFixedKey setup fixed.family credentials interpretation
    (fixed.sourceBinding binding) fixed.key fixed.sign
    (fun _ _ => by simp only [family])
    (fun _ _ => by simp only [family])
    (fun _ _ => by simp only [family, RegisteredBbsPrivateKey.signingKey])
    (fun _ _ => by simp only [family])

end FixedSchemaRawSetup
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.FixedSchemaRawSetup.family
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.FixedSchemaRawSetup.seedFields
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.FixedSchemaRawSetup.sameNonce
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.FixedSchemaRawSetup.sameIssuer
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.FixedSchemaRawSetup.sourceBinding
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.FixedSchemaRawSetup.sourceDeployment
