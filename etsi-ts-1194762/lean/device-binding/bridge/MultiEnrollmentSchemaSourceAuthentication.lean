-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import MultiEnrollmentWireAuthentication
import SchemaPublicSourceAuthentication
import DeviceBinding.RegisteredSchemaAverage

/-! # Multi-enrollment authentication for the public schema and original source

The original verifier starts with the registered public SHA schema query. Its
reply names the request and remains in the same table used for BBS issuer
provisioning, multi-enrollment issuance, the original raw presentation, and
all retained source reads. The relying party checks the account disclosure
on the selected credential before the full source reader can supply a target.
The established account scalar and the other enrollments’ scalar assignments
are public registry inputs to this experiment.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials MultiEnrollmentPreNonce ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {State Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable [SampleableType Nonce]
variable (setup : SchemaRegistrationInput base template)
variable (sourceFamily : ∀ d a, ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
  (setup.withDigest d).request Nonce K PairingTarget)
variable (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
variable (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
variable (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
variable (accountIndex : Fin L) (separate : ∀ j, accountIndex ≠ base.layout.layout.limbsSignedIndex j)
variable (expected : BLSScalar) (other : P256Point → {value : BLSScalar // value ≠ expected})
variable (configs : List FullEnvelopeCredentialConfig)
variable (pre : ∀ d a Q, Pre (Id := Option (OtherDeviceKey Q)) (G1 := BlsG1)
  (L := L) (State := State) (sourceFamily d a).issuerModel.PK)
variable (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client ByteArray)
variable (fallback : ByteArray)

private abbrev schemaEnrollmentWidth :=
  (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).1.2.1

local notation "named" => fun d => SchemaSeedRegistration.requestBase (SchemaRegistrationInput.withDigest setup d)
local notation "payload" => fun d => bytes (configuredDomainPayload (named d))
local notation "width" => schemaEnrollmentWidth (base := base) (profile := profile) valid bitsMatch paramsMatch
local notation "ids" => base.layout.layout.limbsSignedIndex
local notation "issuers" => fun d a => ConfiguredRawFamily.issuerModel (sourceFamily d a)
local notation "registry" => canonicalRegisteredTargetRegistry width accountIndex ids separate expected other
local notation "policy" => PublicAccountPolicy.mk accountIndex expected
private abbrev SchemaWireReader := ∀ d a, (sourceFamily d a).issuerModel.PK → Nonce → ByteArray →
  OracleComp VerifierReads (Option ByteArray)

local notation "WireReader" => SchemaWireReader setup sourceFamily

private def schemaWireSeed (d : BindingDigest) : ProvisionedEnrollmentSeed limbs base.transfer.reps :=
  let misses := (setup.withDigest d).router_misses (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).2
  ⟨setup.address, d, misses.2, misses.1⟩

/-- The bound uses the genuine schema naming query from the empty table. All
six games average over the same schema distribution and retain the sampled
cell during the subsequent issuer and presentation experiment. -/
abbrev multiEnrollmentSchemaWireAuthenticationBound (read : WireReader)
    (qH qG s ht hx T U hb V : Nat) : Prop :=
  let mixed := fun d => mixedProvisionedTargetAuthentication (cfg := base.transfer) registry
    (payload d) (issuers d) (read d) (pre d) (wallet d)
  let original : OracleComp MixedPublicReads Bool := MixedPublicReads.query (.inl (.inr setup.address)) >>= mixed
  let p := (adv (runMixedPublic original (fun _ => none))).toReal
  let cost := qH + 3 * base.scope.disclosureCounts.sum + 6 + registeredVerifierShaCharge profile limbs base.transfer.reps
  let roles := Fintype.card (PARoles profile)
  let err := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + provisionedEnrollmentCollisionLossFromOne limbs cost roles T U V
  let extra := selectedEnrollmentPublicError limbs base.transfer.reps base.transfer.bc cost roles ht hx T U hb V
  ∃ sf : Finset ByteArray, ∀ sk : Finset ByteArray, sf ⊆ sk →
  ∃ hf : Finset ByteArray, ∀ hk : Finset ByteArray, hf ⊆ hk →
    let g := EnrollmentTrials.average ($ᵗ BindingDigest) (fun d =>
      targetWireTrials (profile := profile) (named d) (sourceFamily d) pad valid bitsMatch paramsMatch
        accountIndex separate expected other configs (pre d) (wallet d) fallback T U V
        (some (schemaWireSeed (base := base) setup valid bitsMatch paramsMatch d)) sk hk)
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + extra + p / (2^128 : Nat))

variable (sameNonce : ∀ d a n, (sourceFamily d a).nonceBytes n = (sourceFamily 0 0).nonceBytes n)
variable (registeredCounts : configs.map (·.disclosedIndexes.length) = base.scope.disclosureCounts)
variable (qH qG s : Nat)
variable (signBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator))
  (fun t => physicalSignCost t = true) s)
variable (shaBudget : ∀ d (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet d st n (k.val • p256Generator))
  clientShaCharge qH)
variable (shakeBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator)) asksShake qG)

include sameNonce registeredCounts signBudget shaBudget shakeBudget in
private theorem schemaWireAuthentication_of_exactTarget (read : WireReader)
    (sameTarget : ∀ d a (k : K) n table shake raw message,
      table setup.address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (payload d) issuerDomainTag)) →
      evalVerifierReads table shake (read d a ((sourceFamily d a).issuerModel.pk k) n raw) = some message →
      evalVerifierReads table shake ((sourceFamily d a).originalAccountWireSelectedRead (profile := profile)
        policy configs valid ((sourceFamily d a).issuerModel.pk k) n raw) = some message)
    (ht hx T U hb V : Nat) :
    multiEnrollmentSchemaWireAuthenticationBound (profile := profile) setup sourceFamily pad valid bitsMatch paramsMatch
      accountIndex separate expected other configs pre wallet fallback read qH qG s ht hx T U hb V := by
  unfold multiEnrollmentSchemaWireAuthenticationBound
  intro mixed original p cost roles err extra
  let trials := fun d sk hk => targetWireTrials (profile := profile) (named d) (sourceFamily d) pad valid
    bitsMatch paramsMatch accountIndex separate expected other configs (pre d) (wallet d) fallback T U V
    (some (schemaWireSeed (base := base) setup valid bitsMatch paramsMatch d)) sk hk
  have one : (1 : ℝ) ≤ ((qG+1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le qG)
  have costNonneg : (0 : ℝ) ≤ extra := by
    dsimp [extra, selectedEnrollmentPublicError]
    positivity
  refine queriedSchema_public_quadratic setup.address mixed trials ((qG+1 : Nat) : ℝ)
    (2^128 : Nat) extra err one (by positivity) costNonneg ?_
  intro d
  let seed := schemaWireSeed setup valid bitsMatch paramsMatch d
  have initialized : ProvisionedEnrollmentSeed.cache (some seed) setup.address = some d := by
    simp [ProvisionedEnrollmentSeed.cache, seed, schemaWireSeed]
  have fixedNonce : ∀ a n, (sourceFamily d a).nonceBytes n = (sourceFamily d 0).nonceBytes n :=
    fun a n => (sameNonce d a n).trans (sameNonce d 0 n).symm
  exact multiEnrollment_full_wire_authentication (profile := profile) (named d) (sourceFamily d) pad valid bitsMatch paramsMatch
    accountIndex separate expected other configs (pre d) (wallet d) fallback fixedNonce registeredCounts qH qG s
    (signBudget d) (shaBudget d) (shakeBudget d) ht hx T U hb V (some seed) (read d)
    (fun a k n table sh raw message cache domain accepted =>
      sameTarget d a k n table sh raw message (cache setup.address d initialized) domain accepted)

include sameNonce registeredCounts signBudget shaBudget shakeBudget in
/-- The concrete guarded selected reader requires no separate source
interpretation or attribution premise after the actual public schema query. -/
theorem multiEnrollment_public_schema_original_wire_selected_authentication (ht hx T U hb V : Nat) :
    multiEnrollmentSchemaWireAuthenticationBound (profile := profile) setup sourceFamily pad valid bitsMatch paramsMatch
      accountIndex separate expected other configs pre wallet fallback
      (fun d a => (sourceFamily d a).originalAccountWireSelectedRead (profile := profile) policy configs valid)
      qH qG s ht hx T U hb V :=
  schemaWireAuthentication_of_exactTarget (profile := profile) setup sourceFamily pad valid bitsMatch paramsMatch
    accountIndex separate expected other configs pre wallet fallback sameNonce registeredCounts qH qG s signBudget shaBudget shakeBudget
    _ (by intros; assumption) ht hx T U hb V

private def schemaWireDisclosurePlan (base : BbsEphRequest limbs coreCount L)
    (configs : List FullEnvelopeCredentialConfig) (raw : ByteArray) : List (List ByteArray) :=
  (fullEnvelopePlan configs base.scope.pluginIds raw).getD []

local notation "plan" => schemaWireDisclosurePlan base configs

include sameNonce registeredCounts signBudget shaBudget shakeBudget in
/-- The full source may veto any original presentation. Its accepted source
projection is used on the actual named request, original wire, and public
trace. The account check comes from the concrete composed reader. -/
theorem multiEnrollment_public_schema_original_source_authentication
    (readFull : WireReader) {Bls Tom E2 SourceGT : Type}
    (fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L)
    (deployment : PublicSchemaSourceDeployment (profile := profile) setup sourceFamily configs fixed)
    (sourceProjections : ∀ d a (k : K) n table shake raw message,
      table setup.address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (payload d) issuerDomainTag)) →
      raw.2 = publishedRowsAt plan table shake raw.1 →
      evalVerifierReads table shake (readFull d a ((sourceFamily d a).issuerModel.pk k) n raw.1) = some message →
      Nonempty (OriginalAcceptedSource (deployment.binding d a) ((sourceFamily d a).issuerModel.pk k) n raw table shake message))
    (ht hx T U hb V : Nat) :
    multiEnrollmentSchemaWireAuthenticationBound (profile := profile) setup sourceFamily pad valid bitsMatch paramsMatch
      accountIndex separate expected other configs pre wallet fallback
      (fun d a pk n => (sourceFamily d a).guardOriginalSourceAccount policy configs n (readFull d a pk n))
      qH qG s ht hx T U hb V := by
  apply schemaWireAuthentication_of_exactTarget (profile := profile) setup sourceFamily pad valid bitsMatch paramsMatch
    accountIndex separate expected other configs pre wallet fallback sameNonce registeredCounts qH qG s signBudget shaBudget shakeBudget
    _ _ ht hx T U hb V
  intro d a k n table sh raw message hit provisioned accepted
  obtain ⟨guard, sourceRead⟩ := ((sourceFamily d a).guardOriginalSourceAccount_eq_some_iff policy configs n
    (readFull d a ((sourceFamily d a).issuerModel.pk k) n) table sh raw message).mp accepted
  obtain ⟨source⟩ := sourceProjections d a k n table sh (raw, publishedRowsAt plan table sh raw)
    message hit provisioned rfl sourceRead
  have selected := source.reads_original_wire valid a (requestWithProvisionedDomain_hash (named d) a) provisioned
  exact ((sourceFamily d a).originalAccountWireSelectedRead_eq_some_iff (profile := profile)
    policy configs valid ((sourceFamily d a).issuerModel.pk k) n table sh raw message).mpr ⟨guard, selected⟩

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily
