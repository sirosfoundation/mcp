-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import MultiEnrollmentRegisteredOctetsRead
import MultiEnrollmentRegisteredOctetsPublication
import SchemaPublicSourceAuthentication
import DeviceBinding.RegisteredOctetsPublicAuthentication

/-! # Public schema and account OCTETS authentication

The authorized application fixes the account owner and OCTETS word before
the game. The configured issuer controls issuance. External account and
enrollment authorization are deployment inputs. The game samples the target
device key, uses the genuine registered schema reply, and maps the same word
to its signed selector on the shared SHA table before issuance. Other valid
device keys may obtain credentials for separate selectors. The original
selected credential must disclose that registered word at the reserved
index. A full-source deployment also supplies the existing accepted
original-source projections for its own vetoes.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials MultiEnrollmentPreNonce ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option quotPrecheck false

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {State Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable [SampleableType Nonce]
variable (setup : SchemaRegistrationInput base template)
variable (family : ∀ d a, ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
  (setup.withDigest d).request Nonce K PairingTarget)
variable (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
variable (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
variable (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
variable (accountIndex : Fin L) (word : Octets) (separate : ∀ j, accountIndex ≠ base.layout.layout.limbsSignedIndex j)
variable (configs : List FullEnvelopeCredentialConfig)

private abbrev AccountSetup := BLSScalar × Nat
private abbrev SchemaOctetsReader := ∀ d (c : AccountSetup), (family d c.2).issuerModel.PK → Nonce → ByteArray →
  OracleComp VerifierReads (Option ByteArray)

variable (pre : ∀ d (c : AccountSetup) Q, Pre (Id := Option (OtherRegisteredAccount Q c.1)) (G1 := BlsG1)
  (L := L) (State := State) (family d c.2).issuerModel.PK)
variable (wallet : BindingDigest → AccountSetup → State → Nonce → P256Point → OracleComp Client ByteArray)
variable (fallback : ByteArray)

private def registeredOctetsSchemaPlan (base : BbsEphRequest limbs coreCount L)
    (configs : List FullEnvelopeCredentialConfig) (raw : ByteArray) : List (List ByteArray) :=
  (fullEnvelopePlan configs base.scope.pluginIds raw).getD []

local notation "named" => fun d => (setup.withDigest d).requestBase
local notation "payload" => fun d => bytes (configuredDomainPayload (named d))
local notation "width" => (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).1.2.1
local notation "ids" => base.layout.layout.limbsSignedIndex
local notation "issuers" => fun d (c : AccountSetup) => (family d c.2).issuerModel
local notation "registry" => canonicalRegisteredOctetsAccountRegistry width accountIndex ids separate
local notation "policy" c => PublicAccountPolicy.mk accountIndex (Prod.fst c)
local notation "envelope" d => originalSourceEnvelope (named d) configs
local notation "positionsAt" => List.map FullEnvelopeCredentialConfig.disclosedIndexes configs
local notation "plan" => registeredOctetsSchemaPlan base configs
local notation "orig" => fun d (c : AccountSetup) => (family d c.2).accountDecoratedWireVerifier
  (policy c) (envelope d) positionsAt
local notation "origParsed" => fun d (c : AccountSetup) => (family d c.2).accountDecoratedWireParsed
  (policy c) (envelope d) positionsAt
local notation "pv" => fun d (c : AccountSetup) n => (family d c.2).accountPaddedWireVerifier
  (policy c) (envelope d) positionsAt n pad
local notation "pp" => fun d (c : AccountSetup) n => (family d c.2).accountPaddedWireParsed
  (policy c) (envelope d) positionsAt n pad
local notation "charged" => fun d c st n Q => publishedDisclosureWallet plan Prod.mk (wallet d c st n Q)
local notation "selectedRead" => fun d (c : AccountSetup) => (family d c.2).registeredOctetsSelectedWireRead
  (profile := profile) accountIndex word c.1 configs valid
local notation "Reader" => SchemaOctetsReader setup family

private def octetsSchemaSeed (digest : BindingDigest) : ProvisionedEnrollmentSeed limbs base.transfer.reps :=
  let misses := (setup.withDigest digest).router_misses
    (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).2
  ⟨setup.address, digest, misses.2, misses.1⟩

/-- The actual public-schema/account program and its six games, with the
public disclosure charge and the chronological account-and-domain setup cost. -/
abbrev registeredOctetsSchemaWireAuthenticationBound (read : Reader)
    (qH qG s ht hx T U hb V : Nat) : Prop :=
  let mixed := fun d => mixedRegisteredOctetsTargetAuthentication (cfg := base.transfer) registry
    (bytes word) (payload d) (issuers d) (read d) (pre d) (wallet d)
  let actual : OracleComp MixedPublicReads Bool := MixedPublicReads.query (.inl (.inr setup.address)) >>= mixed
  let p := (adv (runMixedPublic actual (fun _ => none))).toReal
  let cost := qH + 3 * base.scope.disclosureCounts.sum + 6 + registeredVerifierShaCharge profile limbs base.transfer.reps
  let roles := Fintype.card (PARoles profile)
  let err := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + registeredAccountCollisionLoss limbs cost roles T U V
  let extra := selectedEnrollmentPublicError limbs base.transfer.reps base.transfer.bc cost roles ht hx T U hb V
  ∃ sf : Finset ByteArray, ∀ sk : Finset ByteArray, sf ⊆ sk →
  ∃ hf : Finset ByteArray, ∀ hk : Finset ByteArray, hf ⊆ hk →
    let g := EnrollmentTrials.average ($ᵗ BindingDigest) (fun d =>
      publicRegisteredOctetsTargetTrials (profile := profile) base.pedersen (bytes word) (payload d) pad (issuers d)
        (pv d) (pp d) (family 0 0).nonceBytes tomGT tomHT valid base.layout.deviceAttribute.bits
        width accountIndex ids separate (pre d) (charged d) fallback T U V base.generators
        (octetsSchemaSeed (base := base) setup valid bitsMatch paramsMatch d) sk hk)
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + extra + p / (2^128 : Nat))

variable (sameNonce : ∀ d a n, (family d a).nonceBytes n = (family 0 0).nonceBytes n)
variable (registeredCounts : configs.map (·.disclosedIndexes.length) = base.scope.disclosureCounts)
variable (qH qG s : Nat)
variable (signBudget : ∀ d c (k : EnrollmentSecret) st n,
  IsQueryBoundP (wallet d c st n (k.val • p256Generator)) (fun t => physicalSignCost t = true) s)
variable (shaBudget : ∀ d c (k : EnrollmentSecret) st n,
  PFunctor.FreeM.IsChargeBound (wallet d c st n (k.val • p256Generator)) clientShaCharge qH)
variable (shakeBudget : ∀ d c (k : EnrollmentSecret) st n,
  IsQueryBoundP (wallet d c st n (k.val • p256Generator)) asksShake qG)

include sameNonce registeredCounts signBudget shaBudget shakeBudget in
/-- The selected verifier checks the literal registered word and the signed
scalar produced by the actual setup on the original public tables. -/
theorem multiEnrollment_public_schema_registered_octets_selected_authentication (ht hx T U hb V : Nat) :
    registeredOctetsSchemaWireAuthenticationBound (profile := profile) setup family pad valid bitsMatch paramsMatch
      accountIndex word separate configs pre wallet fallback selectedRead qH qG s ht hx T U hb V := by
  unfold registeredOctetsSchemaWireAuthenticationBound
  intro mixed actual p cost roles err extra
  let decorated := fun d (c : AccountSetup) pk n => (family d c.2).registeredOctetsDecoratedWireRead (profile := profile)
    accountIndex word c.1 configs valid pk n
  let selected := fun d (c : AccountSetup) (k : K) n
      (z : InnerDigestNative.Observation DecoratedWire limbs base.transfer.reps × SigningLog) =>
    (family d c.2).decoratedWireChecks (profile := profile) (orig d c n) valid base.layout.deviceAttribute.bits
      ((family d c.2).nonceBytes n) ((family d c.2).issuerModel.pk k) z.1 z.2
  have budgets d c (k : EnrollmentSecret) (st : State) (n : Nonce) := publishedDisclosureWallet_budget
    plan Prod.mk (wallet d c st n (k.val • p256Generator)) qH qG s base.scope.disclosureCounts.sum
    (shaBudget d c k st n) (shakeBudget d c k st n) (signBudget d c k st n)
    (fun raw => fullEnvelopePlan_count_le configs base.scope.pluginIds raw base.scope.disclosureCounts.sum
      (congrArg List.sum registeredCounts).le)
  let misses := (setup.withDigest 0).router_misses (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).2
  have bound := public_schema_registered_octets_device_authentication (profile := profile) base.pedersen setup.address
    misses.2 misses.1 (fun _ => bytes word) payload pad
    (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).2
    issuers orig origParsed pv pp (family 0 0).nonceBytes decorated selected tomGT tomHT valid
    base.layout.deviceAttribute.bits width accountIndex ids separate pre charged fallback
    (qH + 3 * base.scope.disclosureCounts.sum) qG s
    (fun d c k st n => (budgets d c k st n).2.2) (fun d c k st n => (budgets d c k st n).1)
    (fun d c k st n => (budgets d c k st n).2.1) ht hx T U hb V base.generators
    (fun d c n => (family d c.2).accountPaddedWireGenerators (policy c) (envelope d) positionsAt n pad)
    (fun d c n o _ => (family d c.2).accountPaddedWireDomOK (policy c) (envelope d) positionsAt n pad o)
    (fun d c n o _ => (family d c.2).accountPaddedWireCoreDecoded (policy c) (envelope d) positionsAt n pad o)
    (fun d c _ n o _ _ => (family d c.2).accountPaddedWirePositions (policy c) (envelope d) positionsAt n pad o)
    (fun d c n o h => (family d c.2).accountPaddedWireCheckedSelector (policy c) (envelope d) positionsAt n pad o h)
    (fun d c _ n o _ => (family d c.2).accountPaddedWireFramed (policy c) (envelope d) positionsAt n pad o.1.output)
    (by
      intro d c k n table sh o l _ _
      rw [← sameNonce d c.2 n]
      exact (family d c.2).decoratedFixedScore (profile := profile) (orig d c n) (origParsed d c n) pad
        valid base.layout.deviceAttribute.bits ((family d c.2).nonceBytes n) k table sh o l)
    (fun d c k n table sh o l m _ _ accepted fresh =>
      (family d c.2).registeredOctetsDecoratedWireRead_sound (profile := profile) accountIndex word c.1 configs
        valid k n table sh o l m accepted fresh)
  let published := fun d => mixedRegisteredOctetsTargetAuthentication (cfg := base.transfer) registry
    (bytes word) (payload d) (issuers d) (decorated d) (pre d) (charged d)
  have law : runMixedPublic actual (fun _ => none) =ᵈ
      runMixedPublic (MixedPublicReads.query (.inl (.inr setup.address)) >>= published) (fun _ => none) := by
    change runMixedPublic (MixedPublicReads.query (.inl (.inr setup.address)) >>= mixed) (fun _ => none) =ᵈ _
    rw [runMixedPublic_registerSchema_first, runMixedPublic_registerSchema_first]
    apply _root_.EvalDistEq.bind_right
    intro d
    exact mixedRegisteredOctetsTargetAuthentication_publication_law (cfg := base.transfer) registry
      (bytes word) (payload d) (issuers d) (pre d) plan Prod.mk (decorated d) (wallet d) _
  have equal := law.prEvent_eq (· = true)
  dsimp only [p, adv]
  rw [equal]
  exact bound

include sameNonce registeredCounts signBudget shaBudget shakeBudget in
/-- The full source uses the registered account word and mapped label on its
original raw credential. The source projection preserves the original signing
target, and all full-source vetoes remain in the measured event. -/
theorem multiEnrollment_public_schema_registered_octets_source_authentication
    (readFull : Reader) {Bls Tom E2 SourceGT : Type}
    (fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L)
    (deployment : PublicSchemaSourceDeployment (profile := profile) setup family configs fixed)
    (sourceProjections : ∀ d (c : AccountSetup) (k : K) n table shake raw message,
      table setup.address = d →
      c = run (registeredAccountRead (bytes word) (payload d)) table →
      raw.2 = publishedRowsAt plan table shake raw.1 →
      evalVerifierReads table shake (readFull d c ((family d c.2).issuerModel.pk k) n raw.1) = some message →
      Nonempty (OriginalAcceptedSource (deployment.binding d c.2) ((family d c.2).issuerModel.pk k) n raw table shake message))
    (ht hx T U hb V : Nat) :
    registeredOctetsSchemaWireAuthenticationBound (profile := profile) setup family pad valid bitsMatch paramsMatch
      accountIndex word separate configs pre wallet fallback
      (fun d c pk n => (family d c.2).registeredOctetsFullWireRead accountIndex word c.1 configs n (readFull d c pk n))
      qH qG s ht hx T U hb V := by
  unfold registeredOctetsSchemaWireAuthenticationBound
  intro mixed actual p cost roles err extra
  let selected := fun d => mixedRegisteredOctetsTargetAuthentication (cfg := base.transfer) registry
    (bytes word) (payload d) (issuers d) (selectedRead d) (pre d) (wallet d)
  let selectedProgram : OracleComp MixedPublicReads Bool := MixedPublicReads.query (.inl (.inr setup.address)) >>= selected
  have included : adv (runMixedPublic actual (fun _ => none)) ≤ adv (runMixedPublic selectedProgram (fun _ => none)) := by
    change adv (runMixedPublic (MixedPublicReads.query (.inl (.inr setup.address)) >>= mixed) (fun _ => none)) ≤
      adv (runMixedPublic (MixedPublicReads.query (.inl (.inr setup.address)) >>= selected) (fun _ => none))
    unfold adv
    rw [runMixedPublic_registerSchema_first, runMixedPublic_registerSchema_first]
    apply prEvent_bind_mono_of_forall_le
    intro d
    apply mixedRegisteredOctetsTargetAuthentication_mono_of_response (cfg := base.transfer) registry (bytes word)
      (payload d) (issuers d) (pre d)
    intro c k n table sh raw m cache registered accepted
    have hit := cache setup.address d (by simp)
    have installed : c.2 = bbsScalarView (toFieldWord (fixedExpand table (payload d) issuerDomainTag)) :=
      (congrArg Prod.snd registered).trans (congrArg Prod.snd (registeredAccountRead_fixed (bytes word) (payload d) table))
    exact (family d c.2).registeredOctetsFullWireRead_target_of_projection (profile := profile)
      accountIndex word c.1 configs (binding := deployment.binding d c.2) ((family d c.2).issuerModel.pk k)
      n raw table sh (readFull d c ((family d c.2).issuerModel.pk k) n)
      (fun message read => sourceProjections d c k n table sh (raw, publishedRowsAt plan table sh raw)
        message hit registered rfl read) valid c.2 (requestWithProvisionedDomain_hash (named d) c.2) installed m accepted
  obtain ⟨sf, bounded⟩ := multiEnrollment_public_schema_registered_octets_selected_authentication (profile := profile)
    setup family pad valid bitsMatch paramsMatch accountIndex word separate configs pre wallet fallback
    sameNonce registeredCounts qH qG s signBudget shaBudget shakeBudget ht hx T U hb V
  refine ⟨sf, fun sk inc => ?_⟩
  obtain ⟨hf, covers⟩ := bounded sk inc
  refine ⟨hf, fun hk ih => ?_⟩
  intro g
  have positive : 0 ≤ (min 1 (g.recovery err)).toReal + g.issuer + extra := by
    unfold EnrollmentTrials.issuer extra selectedEnrollmentPublicError
    positivity
  exact authentication_bound_of_event_le ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (prEvent_ne_top _) included) (by positivity) positive (covers hk ih)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily
