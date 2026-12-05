-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DisclosurePublication
import DeviceBinding.MultiEnrollmentProvisionedPublicExperiment

/-! # Public disclosure publication for the multi-enrollment source verifier

The raw wallet can leave OCTETS publication to the verifier. Moving those
same public reads to the end of the wallet preserves the original signing
history, the adaptive verifier reads, and the final freshness result.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd CanonicalFourSlot Socket

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 RawOut Out State Nonce : Type} {L limbs : Nat} {cfg : TransferConfig}
variable {Id : P256Point → Type} [SampleableType Nonce]

/-- The actual public SHA program is unchanged by moving the reads to the
end of the wallet, for a fixed exterior SHAKE function and target secret. -/
theorem provisionedMultiEnrolledReadVerifier_publication {Owner : Type}
    (registry : PresentationEnrollmentRegistry Owner L cfg.bx limbs) (payload : ByteArray)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (plan : RawOut → List (List ByteArray)) (wire : RawOut → List (List Nat) → Out)
    (read : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (secret : P256Scalar) (sh : ByteArray → Prefix128)
    (pre : ∀ a, MultiEnrollmentPreNonce.Pre (Id := Owner) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client RawOut) (log : SigningLog) :
    provisionedMultiEnrolledReadVerifier (cfg := cfg) registry payload issuers
      (fun a pk n => readAfterDisclosurePublication plan wire (read a pk n)) secret sh pre wallet log =
    provisionedMultiEnrolledReadVerifier (cfg := cfg) registry payload issuers read secret sh pre
      (fun st n Q => publishedDisclosureWallet plan wire (wallet st n Q)) log := by
  simp only [provisionedMultiEnrolledReadVerifier, provisionIssuer, multiEnrolledReadVerifier,
    withMultiEnrollment, originalReadVerifier_publication]

/-- The same law under a sampled target key and both lazy public tables. The
caller may start with any SHA cache, including the registered schema reply. -/
theorem mixedProvisionedTargetAuthentication_publication_law
    (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
    (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (plan : RawOut → List (List ByteArray)) (wire : RawOut → List (List Nat) → Out)
    (read : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (pre : ∀ a Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client RawOut) (cache : Cache) :
    runMixedPublic (mixedProvisionedTargetAuthentication (cfg := cfg) registry payload issuers
      (fun a pk n => readAfterDisclosurePublication plan wire (read a pk n)) pre wallet) cache =ᵈ
    runMixedPublic (mixedProvisionedTargetAuthentication (cfg := cfg) registry payload issuers read pre
      (fun st n Q => publishedDisclosureWallet plan wire (wallet st n Q))) cache := by
  let source := fun a pk n => readAfterDisclosurePublication plan wire (read a pk n)
  let published := fun st n Q => publishedDisclosureWallet plan wire (wallet st n Q)
  obtain ⟨ftSource, actual⟩ := mixedProvisionedTargetAuthentication_law (cfg := cfg) registry payload issuers
    source pre wallet cache
  obtain ⟨ftPublished, augmented⟩ := mixedProvisionedTargetAuthentication_law (cfg := cfg) registry payload issuers
    read pre published cache
  let keys := ftSource ∪ ftPublished
  have left := actual keys Finset.subset_union_left
  have right := augmented keys Finset.subset_union_right
  refine left.symm.trans ?_
  refine EvalDistEq.trans ?_ right
  apply _root_.EvalDistEq.bind_right
  intro e
  apply _root_.EvalDistEq.bind_right
  intro d
  let Q := d.val • p256Generator
  let reg := registry Q (smul_ne_zero d.property p256Generator_ne_zero)
  dsimp only [source, published]
  rw [provisionedMultiEnrolledReadVerifier_publication (cfg := cfg) reg payload issuers plan wire read d.val
    (exteriorShakeTable keys e) (fun a => pre a Q) wallet []]

private theorem originalReadVerifier_unsigned_mono (table : ByteArray → BindingDigest)
    (secret : P256Scalar) (sh : ByteArray → Prefix128) (wallet : OracleComp Client Out) (log : SigningLog)
    (readFull readSelected : Out → OracleComp VerifierReads (Option ByteArray))
    (included : ∀ observed o l, sourceUnsigned l (evalVerifierReads table observed (readFull o)) = true →
      sourceUnsigned l (evalVerifierReads table observed (readSelected o)) = true) :
    adv (simulateQ (Signing.Table.fixed table) (originalReadVerifier secret sh wallet log readFull)) ≤
      adv (simulateQ (Signing.Table.fixed table) (originalReadVerifier secret sh wallet log readSelected)) := by
  simp only [adv, originalReadVerifier, simulateQ_bind, Signing.simulateQ_fixed_liftCoins,
    runVerifierReads_fixed, pure_bind, simulateQ_pure]
  apply prEvent_bind_mono_of_forall_le
  intro x
  apply prEvent_bind_mono_of_forall_le
  intro z
  let observed := joinedShake sh x.1
  let a := sourceUnsigned z.1.2 (evalVerifierReads table observed (readFull z.1.1))
  let b := sourceUnsigned z.1.2 (evalVerifierReads table observed (readSelected z.1.1))
  change Pr{let c ← pure a}[c = true] ≤ Pr{let c ← pure b}[c = true]
  by_cases ok : a = true
  · have yes : b = true := included observed z.1.1 z.1.2 ok
    simp [ok, yes]
  · simp [Bool.eq_false_iff.mpr ok]

private theorem provisionedMultiEnrolledReadVerifier_mono {Owner : Type}
    (registry : PresentationEnrollmentRegistry Owner L cfg.bx limbs) (payload : ByteArray)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (readFull readSelected : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (secret : P256Scalar) (sh : ByteArray → Prefix128)
    (pre : ∀ a, MultiEnrollmentPreNonce.Pre (Id := Owner) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (cache : Cache)
    (included : ∀ a (k : (issuers a).K) n table shake o l,
      (∀ key digest, cache key = some digest → table key = digest) →
      a = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      sourceUnsigned l (evalVerifierReads table shake (readFull a ((issuers a).pk k) n o)) = true →
      sourceUnsigned l (evalVerifierReads table shake (readSelected a ((issuers a).pk k) n o)) = true) :
    let full := provisionedMultiEnrolledReadVerifier (cfg := cfg) registry payload issuers readFull secret sh pre wallet []
    let selected := provisionedMultiEnrolledReadVerifier (cfg := cfg) registry payload issuers readSelected secret sh pre wallet []
    adv (Prod.fst <$> runPublic full cache) ≤ adv (Prod.fst <$> runPublic selected cache) := by
  intro full selected
  apply lazy_adv_mono_of_fixed_from full selected cache
  intro table consistent
  simp only [adv, full, selected, provisionedMultiEnrolledReadVerifier, provisionIssuer, simulateQ_bind, nativeExpand_fixed,
    pure_bind, multiEnrolledReadVerifier, withMultiEnrollment, Signing.simulateQ_fixed_liftCoins]
  apply prEvent_bind_mono_of_forall_le
  intro k
  apply prEvent_bind_mono_of_forall_le
  intro z
  let a := bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag))
  exact originalReadVerifier_unsigned_mono table secret sh _ [] _ _
    (fun shake o l => included a k z.2 table shake o l consistent rfl)

/-- The selected reader counts every successful fresh output of the full
reader on compatible public tables, even if its adaptive read addresses differ. -/
theorem mixedProvisionedTargetAuthentication_mono
    (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
    (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (readFull readSelected : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (pre : ∀ a Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (cache : Cache)
    (included : ∀ a (k : (issuers a).K) n table shake o l,
      (∀ key digest, cache key = some digest → table key = digest) →
      a = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      sourceUnsigned l (evalVerifierReads table shake (readFull a ((issuers a).pk k) n o)) = true →
      sourceUnsigned l (evalVerifierReads table shake (readSelected a ((issuers a).pk k) n o)) = true) :
    adv (runMixedPublic (mixedProvisionedTargetAuthentication (cfg := cfg) registry payload issuers readFull pre wallet) cache) ≤
      adv (runMixedPublic (mixedProvisionedTargetAuthentication (cfg := cfg) registry payload issuers readSelected pre wallet) cache) := by
  obtain ⟨ftFull, lawFull⟩ := mixedProvisionedTargetAuthentication_law (cfg := cfg) registry payload issuers
    readFull pre wallet cache
  obtain ⟨ftSelected, lawSelected⟩ := mixedProvisionedTargetAuthentication_law (cfg := cfg) registry payload issuers
    readSelected pre wallet cache
  let keys := ftFull ∪ ftSelected
  unfold adv
  rw [← (lawFull keys Finset.subset_union_left).prEvent_eq (· = true),
    ← (lawSelected keys Finset.subset_union_right).prEvent_eq (· = true)]
  apply prEvent_bind_mono_of_forall_le
  intro e
  apply prEvent_bind_mono_of_forall_le
  intro d
  let Q := d.val • p256Generator
  let reg := registry Q (smul_ne_zero d.property p256Generator_ne_zero)
  exact provisionedMultiEnrolledReadVerifier_mono (cfg := cfg) reg payload issuers readFull readSelected d.val
    (exteriorShakeTable keys e) (fun a => pre a Q) wallet cache included

/-- Returning the same bytes suffices to preserve source acceptance and
freshness under the same cache and provisioned issuer. -/
theorem mixedProvisionedTargetAuthentication_mono_of_response
    (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
    (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (readFull readSelected : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (pre : ∀ a Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (cache : Cache)
    (included : ∀ a (k : (issuers a).K) n table shake o m,
      (∀ key digest, cache key = some digest → table key = digest) →
      a = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      evalVerifierReads table shake (readFull a ((issuers a).pk k) n o) = some m →
      evalVerifierReads table shake (readSelected a ((issuers a).pk k) n o) = some m) :
    adv (runMixedPublic (mixedProvisionedTargetAuthentication (cfg := cfg) registry payload issuers readFull pre wallet) cache) ≤
      adv (runMixedPublic (mixedProvisionedTargetAuthentication (cfg := cfg) registry payload issuers readSelected pre wallet) cache) := by
  apply mixedProvisionedTargetAuthentication_mono (cfg := cfg) registry payload issuers readFull readSelected pre wallet cache
  intro a k n table shake o l consistent domain accepted
  cases h : evalVerifierReads table shake (readFull a ((issuers a).pk k) n o) with
  | none => simp [h, sourceUnsigned] at accepted
  | some m => rwa [included a k n table shake o m consistent domain h, ← h]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
