-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import SchemaSeededSourceAuthentication
import DeviceBinding.RegisteredSchemaAverage

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {State Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]

/-- The registered reader family uses the same issuer key law and secrets
    before and after the schema reply. Its signing routine uses the
    provisioned BBS domain and its sampled key. Each key index denotes
    the one configured public wire. -/
structure PublicSchemaSourceDeployment
    (setup : SchemaRegistrationInput base template)
    (sourceFamily : ∀ d a, ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (setup.withDigest d).request Nonce K PairingTarget)
    (credentials : List FullEnvelopeCredentialConfig)
    {Bls Tom E2 SourceGT : Type}
    (fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L) where
  binding : ∀ d a, (sourceFamily d a).OriginalSourceBinding (profile := profile) credentials fixed
  keyLaw : ∀ d a, (sourceFamily d a).keyGen = (sourceFamily 0 0).keyGen
  secretKey : ∀ d a k, ((sourceFamily d a).key k).scalar = ((sourceFamily 0 0).key k).scalar
  registeredKey : ∀ d a (k : K), ((sourceFamily d a).issuerModel.pk k).wire = base.scope.issuerKey
  honestSign : Nat → K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar)
  signingRoutine : ∀ d a, (sourceFamily d a).sign = honestSign a

variable [SampleableType Nonce]

/-- The six-game bound for the raw reader on the registered public schema draw. -/
abbrev schemaPublicRawAuthenticationBound
    (setup : SchemaRegistrationInput base template)
    (sourceFamily : ∀ d a, ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (setup.withDigest d).request Nonce K PairingTarget)
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (credentials : List FullEnvelopeCredentialConfig)
    (readFull : ∀ d a, (sourceFamily d a).issuerModel.PK → Nonce → ByteArray →
      OracleComp VerifierReads (Option ByteArray))
    (pre : ∀ d a, (sourceFamily d a).issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client ByteArray) (fallback : ByteArray)
    (qH qG s : Nat)
    (ht hx T U hb V : Nat) : Prop :=
    let named := setup.withDigest
    let payload := fun d => bytes (configuredDomainPayload (named d).requestBase)
    let signedIndex := base.layout.layout.limbsSignedIndex
    let schemaWidth := base.layout.deviceAttribute.bits
    let width := (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).1.2.1
    let issuers := fun d a => (sourceFamily d a).issuerModel
    let positions := credentials.map (·.disclosedIndexes)
    let envelope := fun d (raw : DecoratedWire) =>
      buildFullEnvelope (named d).requestBase.scope.context credentials base.scope.pluginIds raw.1 raw.2
    let original := fun d a => (sourceFamily d a).decoratedWireVerifier (envelope d) positions
    let verifier := fun d a n => (sourceFamily d a).padDecoratedWire pad (original d a n)
    let parsed := fun d a n => (sourceFamily d a).padDecoratedWireParsed pad
      ((sourceFamily d a).decoratedWireParsed (envelope d) positions n)
    let encodeNonce := (sourceFamily 0 0).nonceBytes
    let plan := fun (raw : ByteArray) => (fullEnvelopePlan credentials base.scope.pluginIds raw).getD []
    let pack := fun (raw : ByteArray) (mapped : List (List Nat)) => (raw, mapped)
    let charged := fun d st n Q => publishedDisclosureWallet plan pack (wallet d st n Q)
    let padded := fun d st n Q => padWallet pad (charged d st n Q)
    let roles := Fintype.card (PARoles profile)
    let cost := qH + 3*base.scope.disclosureCounts.sum + 6 + registeredVerifierShaCharge profile limbs base.transfer.reps
    let publicErr := selectedEnrollmentPublicError limbs base.transfer.reps base.transfer.bc cost roles ht hx T U hb V
    let err := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + provisionedEnrollmentCollisionLossFromOne limbs cost roles T U V
    let trials := fun d (shakeKeys shaKeys : Finset ByteArray) =>
      EnrollmentTrials.average ($ᵗ (↥shakeKeys → Prefix128)) (fun e =>
        EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun k : EnrollmentSecret =>
          (provisionedEnrollmentTrials (profile := profile) base.pedersen (payload d) shaKeys (issuers d)
            (verifier d) (parsed d) encodeNonce tomGT tomHT valid schemaWidth k.val
            (exteriorShakeTable shakeKeys e) (signingKeyEnrollment base.transfer.bx width k)
            signedIndex (pre d) (padded d) fallback T U V base.generators
            (fun x => Function.update (bbsOutsideBytes x) setup.address d)).named))
    let actual : OracleComp MixedPublicReads Bool := do
      let d ← MixedPublicReads.query (.inl (.inr setup.address))
      mixedRandomProvisionedRead (payload d) (issuers d) (readFull d) width signedIndex (pre d) (wallet d)
    let p := (adv (runMixedPublic actual (fun _ => none))).toReal
    ∃ shakeFootprint : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, shakeFootprint ⊆ shakeKeys →
    ∃ shaFootprint : Finset ByteArray, ∀ shaKeys : Finset ByteArray, shaFootprint ⊆ shaKeys →
      let g := EnrollmentTrials.average ($ᵗ BindingDigest) (fun d => trials d shakeKeys shaKeys)
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat))

/-- Run the original raw reader after the first public schema query.
    The six games use that draw, actual issuer provisioning and
    sampled enrollment. Each successful raw read must
    give the exact target in the concrete selected read on the same
    public world. -/
theorem provisioned_public_schema_raw_read_authentication
    (setup : SchemaRegistrationInput base template)
    (sourceFamily : ∀ d a, ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (setup.withDigest d).request Nonce K PairingTarget)
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (sameNonce : ∀ d a n, (sourceFamily d a).nonceBytes n = (sourceFamily 0 0).nonceBytes n)
    (credentials : List FullEnvelopeCredentialConfig)
    (registeredCounts : credentials.map (·.disclosedIndexes.length) = base.scope.disclosureCounts)
    (readFull : ∀ d a, (sourceFamily d a).issuerModel.PK → Nonce → ByteArray →
      OracleComp VerifierReads (Option ByteArray))
    (sameTarget : ∀ d a (k : K) n table shake raw message,
      table setup.address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload (setup.withDigest d).requestBase)) issuerDomainTag)) →
      evalVerifierReads table shake (readFull d a ((sourceFamily d a).issuerModel.pk k) n raw) = some message →
      evalVerifierReads table shake ((sourceFamily d a).originalWireSelectedRead (profile := profile)
        credentials valid ((sourceFamily d a).issuerModel.pk k) n raw) = some message)
    (pre : ∀ d a, (sourceFamily d a).issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client ByteArray) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ d (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet d st n (k.val • p256Generator))
      clientShaCharge qH)
    (shakeBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) :
    schemaPublicRawAuthenticationBound (profile := profile) setup sourceFamily pad valid bitsMatch paramsMatch credentials readFull
      pre wallet fallback qH qG s ht hx T U hb V := by
  unfold schemaPublicRawAuthenticationBound
  intro named payload signedIndex schemaWidth width issuers positions envelope original verifier parsed encodeNonce
    plan pack charged padded roles cost publicErr err trials actual p
  have one : (1 : ℝ) ≤ ((qG+1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le qG)
  have nonceNonneg : (0 : ℝ) ≤ ((2^128 : Nat) : ℝ) := by positivity
  have errorNonneg : (0 : ℝ) ≤ publicErr := by
    dsimp [publicErr, selectedEnrollmentPublicError]
    positivity
  apply registeredSchema_public_quadratic (cfg := base.transfer) setup.address payload issuers readFull
    width signedIndex pre wallet trials _ _ _ err one nonceNonneg errorNonneg
  intro d
  have fixedNonce : ∀ a n, (sourceFamily d a).nonceBytes n = (sourceFamily d 0).nonceBytes n :=
    fun a n => (sameNonce d a n).trans (sameNonce d 0 n).symm
  have localBound := provisioned_schema_named_raw_read_authentication (profile := profile)
    (named d) (sourceFamily d) pad valid bitsMatch paramsMatch fixedNonce credentials registeredCounts
    (readFull d) (sameTarget d) (pre d) (wallet d) fallback qH qG s
    (signBudget d) (shaBudget d) (shakeBudget d) ht hx T U hb V
  have nonce : (sourceFamily d 0).nonceBytes = encodeNonce := funext (sameNonce d 0)
  unfold schemaNamedRawAuthenticationBound at localBound
  rw [nonce] at localBound
  exact localBound

/-- The original wire reader runs on the request named by the first
    public SHA schema query. Its six experiments average over that actual
    reply, the enrolled P-256 key and the ordinary lazy SHAKE table.
    The acceptance premise is the certified source projection on that
    exact request, original wire, and public trace. -/
theorem provisioned_public_schema_original_source_authentication
    (setup : SchemaRegistrationInput base template)
    (sourceFamily : ∀ d a, ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (setup.withDigest d).request Nonce K PairingTarget)
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (sameNonce : ∀ d a n, (sourceFamily d a).nonceBytes n = (sourceFamily 0 0).nonceBytes n)
    (credentials : List FullEnvelopeCredentialConfig)
    (registeredCounts : credentials.map (·.disclosedIndexes.length) = base.scope.disclosureCounts)
    (readFull : ∀ d a, (sourceFamily d a).issuerModel.PK → Nonce → ByteArray →
      OracleComp VerifierReads (Option ByteArray))
    {Bls Tom E2 SourceGT : Type}
    (fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L)
    (deployment : PublicSchemaSourceDeployment (profile := profile) setup sourceFamily credentials fixed)
    (sourceProjections : ∀ d a (k : K) n table shake raw message,
      table setup.address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload (setup.withDigest d).requestBase)) issuerDomainTag)) →
      raw.2 = publishedRowsAt
        (fun bytes => (fullEnvelopePlan credentials base.scope.pluginIds bytes).getD []) table shake raw.1 →
      evalVerifierReads table shake (readFull d a ((sourceFamily d a).issuerModel.pk k) n raw.1) = some message →
      Nonempty (OriginalAcceptedSource (deployment.binding d a) ((sourceFamily d a).issuerModel.pk k) n raw table shake message))
    (pre : ∀ d a, (sourceFamily d a).issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client ByteArray) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ d (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet d st n (k.val • p256Generator))
      clientShaCharge qH)
    (shakeBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) :
    schemaPublicRawAuthenticationBound (profile := profile) setup sourceFamily pad valid bitsMatch paramsMatch credentials readFull
      pre wallet fallback qH qG s ht hx T U hb V :=
  provisioned_public_schema_raw_read_authentication (profile := profile) setup sourceFamily
    pad valid bitsMatch paramsMatch sameNonce credentials registeredCounts readFull
    (by
      intro d a k n table shake raw message hit provisioned accepted
      obtain ⟨source⟩ := sourceProjections d a k n table shake
        (raw, publishedRowsAt
          (fun bytes => (fullEnvelopePlan credentials base.scope.pluginIds bytes).getD [])
          table shake raw) message hit provisioned rfl accepted
      exact source.reads_original_wire valid a
        (requestWithProvisionedDomain_hash (setup.withDigest d).requestBase a) provisioned)
    pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V

/-- The selected BBS and EPH byte reader runs on the original raw wire
    after the genuine public schema query, issuer provisioning and
    enrollment. Its result has the six-game bound with the original
    physical freshness log, native disclosure reads and existing costs. -/
theorem provisioned_public_schema_original_wire_selected_authentication
    (setup : SchemaRegistrationInput base template)
    (sourceFamily : ∀ d a, ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (setup.withDigest d).request Nonce K PairingTarget)
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (sameNonce : ∀ d a n, (sourceFamily d a).nonceBytes n = (sourceFamily 0 0).nonceBytes n)
    (credentials : List FullEnvelopeCredentialConfig)
    (registeredCounts : credentials.map (·.disclosedIndexes.length) = base.scope.disclosureCounts)
    (pre : ∀ d a, (sourceFamily d a).issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client ByteArray) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ d (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet d st n (k.val • p256Generator))
      clientShaCharge qH)
    (shakeBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) :
    schemaPublicRawAuthenticationBound (profile := profile) setup sourceFamily pad valid bitsMatch paramsMatch credentials
      (fun d a => (sourceFamily d a).originalWireSelectedRead (profile := profile) credentials valid)
      pre wallet fallback qH qG s ht hx T U hb V :=
  provisioned_public_schema_raw_read_authentication (profile := profile) setup sourceFamily
    pad valid bitsMatch paramsMatch sameNonce credentials registeredCounts
    (fun d a => (sourceFamily d a).originalWireSelectedRead (profile := profile) credentials valid)
    (by intros; assumption)
    pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.provisioned_public_schema_original_source_authentication

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.provisioned_public_schema_original_wire_selected_authentication
