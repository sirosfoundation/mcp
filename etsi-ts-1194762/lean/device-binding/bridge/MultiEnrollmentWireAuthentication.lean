-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import MultiEnrollmentOriginalWireRead
import DeviceBinding.MultiEnrollmentProvisionedPublicAuthentication
import DeviceBinding.MultiEnrollmentDisclosurePublication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials MultiEnrollmentPreNonce ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {limbs coreCount L : Nat} {profile : Profile}
variable (base : BbsEphRequest limbs coreCount L)
variable {State Nonce K PairingTarget : Type} {template : AnnexPresentationRequest}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable [SampleableType Nonce]
variable (family : ∀ a, ConfiguredRawFamily (requestWithProvisionedDomain base a) template Nonce K PairingTarget)
variable (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
variable (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
variable (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
variable (accountIndex : Fin L) (separate : ∀ j, accountIndex ≠ base.layout.layout.limbsSignedIndex j)
variable (expected : BLSScalar) (other : P256Point → {v : BLSScalar // v ≠ expected})
variable (configs : List FullEnvelopeCredentialConfig)
variable (pre : ∀ a Q, Pre (Id := Option (OtherDeviceKey Q)) (G1 := BlsG1)
  (L := L) (State := State) (family a).issuerModel.PK)
variable (wallet : State → Nonce → P256Point → OracleComp Client ByteArray)
variable (fallback : ByteArray)

private def targetDisclosurePlan (b : BbsEphRequest limbs coreCount L)
    (cs : List FullEnvelopeCredentialConfig) (raw : ByteArray) : List (List ByteArray) :=
  (fullEnvelopePlan cs b.scope.pluginIds raw).getD []

set_option quotPrecheck false

local notation "payload" => bytes (configuredDomainPayload base)
local notation "width" => (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).1.2.1
local notation "ids" => base.layout.layout.limbsSignedIndex
local notation "issuers" => fun a => (family a).issuerModel
local notation "policy" => (⟨accountIndex, expected⟩ : PublicAccountPolicy L)
local notation "envelope" => originalSourceEnvelope base configs
local notation "pos" => List.map FullEnvelopeCredentialConfig.disclosedIndexes configs
local notation "plan" => targetDisclosurePlan base configs
local notation "registry" => canonicalRegisteredTargetRegistry width accountIndex ids separate expected other
local notation "orig" => fun a => (family a).accountDecoratedWireVerifier policy envelope pos
local notation "pv" => fun a n => (family a).accountPaddedWireVerifier policy envelope pos n pad
local notation "pp" => fun a n => (family a).accountPaddedWireParsed policy envelope pos n pad
local notation "charged" => fun st n Q => publishedDisclosureWallet plan Prod.mk (wallet st n Q)

/-- The six named experiments for this source verifier. The wallet pays the
three SHA reads for each disclosed octet-string attribute. -/
noncomputable def targetWireTrials (T U V : Nat) (seed : Option (ProvisionedEnrollmentSeed limbs base.transfer.reps))
    (sk hk : Finset ByteArray) : EnrollmentTrials :=
  publicProvisionedRegisteredTargetTrials (profile := profile) base.pedersen payload pad issuers pv pp (family 0).nonceBytes
    tomGT tomHT valid base.layout.deviceAttribute.bits width accountIndex ids separate expected other pre charged
    fallback T U V base.generators seed sk hk

/-- Raw presentation authentication under a public account policy, with any
other eligible P-256 keys admitted under the same issuer. The scalar is read
on the selected credential before the verifier accepts. -/
theorem multiEnrollment_original_wire_selected_authentication
    (sameNonce : ∀ a n, (family a).nonceBytes n = (family 0).nonceBytes n)
    (registeredCounts : configs.map (·.disclosedIndexes.length) = base.scope.disclosureCounts)
    (qH qG s : Nat)
    (signBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet st n (k.val • p256Generator))
      clientShaCharge qH)
    (shakeBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (seed : Option (ProvisionedEnrollmentSeed limbs base.transfer.reps)) :
    let read := fun a => (family a).originalAccountWireSelectedRead (profile := profile) policy configs valid
    let game := mixedProvisionedTargetAuthentication (cfg := base.transfer) registry payload issuers read pre wallet
    let p := (adv (runMixedPublic game (ProvisionedEnrollmentSeed.cache seed))).toReal
    let cost := qH + 3*base.scope.disclosureCounts.sum + 6 + registeredVerifierShaCharge profile limbs base.transfer.reps
    let roles := Fintype.card (PARoles profile)
    let err := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + provisionedMultiEnrollmentCollisionLoss limbs cost roles T U V seed
    let extra := selectedEnrollmentPublicError limbs base.transfer.reps base.transfer.bc cost roles ht hx T U hb V
    ∃ sf : Finset ByteArray, ∀ sk : Finset ByteArray, sf ⊆ sk →
    ∃ hf : Finset ByteArray, ∀ hk : Finset ByteArray, hf ⊆ hk →
      let g := targetWireTrials (profile := profile) base family pad valid bitsMatch paramsMatch
        accountIndex separate expected other configs pre wallet fallback T U V seed sk hk
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + extra + p / (2^128 : Nat)) := by
  intro read game p cost roles err extra
  let decorated := fun a pk n => (family a).accountDecoratedWireRead (profile := profile)
    policy envelope pos n valid base.layout.deviceAttribute.bits pk
  let selected := fun a (k : K) n (z : InnerDigestNative.Observation DecoratedWire limbs base.transfer.reps × SigningLog) =>
    (family a).decoratedWireChecks (profile := profile) (orig a n) valid base.layout.deviceAttribute.bits
      ((family a).nonceBytes n) ((family a).issuerModel.pk k) z.1 z.2
  have budgets (k : EnrollmentSecret) (st : State) (n : Nonce) := publishedDisclosureWallet_budget
    plan Prod.mk (wallet st n (k.val • p256Generator)) qH qG s base.scope.disclosureCounts.sum
    (shaBudget k st n) (shakeBudget k st n) (signBudget k st n)
    (fun raw => fullEnvelopePlan_count_le configs base.scope.pluginIds raw base.scope.disclosureCounts.sum
      (congrArg List.sum registeredCounts).le)
  have bounded := public_provisioned_registered_device_authentication (profile := profile) base.pedersen payload pad
    (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).2
    issuers orig (fun a => (family a).accountDecoratedWireParsed policy envelope pos) pv pp (family 0).nonceBytes
    decorated selected tomGT tomHT valid base.layout.deviceAttribute.bits width accountIndex ids separate expected other pre
    charged fallback (qH + 3*base.scope.disclosureCounts.sum) qG s
    (fun k st n => (budgets k st n).2.2) (fun k st n => (budgets k st n).1) (fun k st n => (budgets k st n).2.1)
    ht hx T U hb V base.generators (fun a n => (family a).accountPaddedWireGenerators policy envelope pos n pad)
    (fun a n o _ => (family a).accountPaddedWireDomOK policy envelope pos n pad o)
    (fun a n o _ => (family a).accountPaddedWireCoreDecoded policy envelope pos n pad o)
    (fun a _ n o _ _ => (family a).accountPaddedWirePositions policy envelope pos n pad o)
    (fun a n o h => (family a).accountPaddedWireCheckedSelector policy envelope pos n pad o h)
    (fun a _ n o _ => (family a).accountPaddedWireFramed policy envelope pos n pad o.1.output)
    seed (by
      intro a k n table sh o l _ _
      rw [← sameNonce a n]
      exact (family a).decoratedFixedScore (profile := profile) (orig a n)
        ((family a).accountDecoratedWireParsed policy envelope pos n) pad valid base.layout.deviceAttribute.bits
        ((family a).nonceBytes n) k table sh o l)
    (fun a k n table sh o l m _ _ accepted fresh =>
      (family a).accountDecoratedWireRead_sound (profile := profile) policy envelope pos n valid
        base.layout.deviceAttribute.bits k table sh o l m accepted fresh)
  have equal := (mixedProvisionedTargetAuthentication_publication_law (cfg := base.transfer)
    registry payload issuers plan Prod.mk decorated pre wallet (ProvisionedEnrollmentSeed.cache seed)).prEvent_eq (· = true)
  change adv (runMixedPublic game _) = adv (runMixedPublic
    (mixedProvisionedTargetAuthentication (cfg := base.transfer) registry payload issuers decorated pre charged) _) at equal
  dsimp only [p]
  rw [equal]
  exact bounded

/-- Any additional verifier checks may veto acceptance. Each accepted source read
returns the same message on the registered account and provisioned public tables. -/
theorem multiEnrollment_full_wire_authentication
    (sameNonce : ∀ a n, (family a).nonceBytes n = (family 0).nonceBytes n)
    (registeredCounts : configs.map (·.disclosedIndexes.length) = base.scope.disclosureCounts)
    (qH qG s : Nat)
    (signBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet st n (k.val • p256Generator))
      clientShaCharge qH)
    (shakeBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (seed : Option (ProvisionedEnrollmentSeed limbs base.transfer.reps))
    (readFull : ∀ a, (family a).issuerModel.PK → Nonce → ByteArray → OracleComp VerifierReads (Option ByteArray))
    (sameTarget : ∀ a (k : K) n table shake raw m,
      (∀ key digest, ProvisionedEnrollmentSeed.cache seed key = some digest → table key = digest) →
      a = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      evalVerifierReads table shake (readFull a ((family a).issuerModel.pk k) n raw) = some m →
      evalVerifierReads table shake ((family a).originalAccountWireSelectedRead (profile := profile) policy configs
        valid ((family a).issuerModel.pk k) n raw) = some m) :
    let game := mixedProvisionedTargetAuthentication (cfg := base.transfer) registry payload issuers readFull pre wallet
    let p := (adv (runMixedPublic game (ProvisionedEnrollmentSeed.cache seed))).toReal
    let cost := qH + 3*base.scope.disclosureCounts.sum + 6 + registeredVerifierShaCharge profile limbs base.transfer.reps
    let roles := Fintype.card (PARoles profile)
    let err := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + provisionedMultiEnrollmentCollisionLoss limbs cost roles T U V seed
    let extra := selectedEnrollmentPublicError limbs base.transfer.reps base.transfer.bc cost roles ht hx T U hb V
    ∃ sf : Finset ByteArray, ∀ sk : Finset ByteArray, sf ⊆ sk →
    ∃ hf : Finset ByteArray, ∀ hk : Finset ByteArray, hf ⊆ hk →
      let g := targetWireTrials (profile := profile) base family pad valid bitsMatch paramsMatch
        accountIndex separate expected other configs pre wallet fallback T U V seed sk hk
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + extra + p / (2^128 : Nat)) := by
  intro game p cost roles err extra
  let read := fun a => (family a).originalAccountWireSelectedRead (profile := profile) policy configs valid
  have included := mixedProvisionedTargetAuthentication_mono_of_response (cfg := base.transfer)
    registry payload issuers readFull read pre wallet (ProvisionedEnrollmentSeed.cache seed) sameTarget
  obtain ⟨sf, bounded⟩ := multiEnrollment_original_wire_selected_authentication (profile := profile)
    base family pad valid bitsMatch paramsMatch accountIndex separate expected other configs pre wallet fallback
    sameNonce registeredCounts qH qG s signBudget shaBudget shakeBudget ht hx T U hb V seed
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
