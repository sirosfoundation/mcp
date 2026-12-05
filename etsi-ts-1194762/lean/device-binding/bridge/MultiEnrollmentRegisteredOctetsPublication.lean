-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DisclosurePublication
import DeviceBinding.RegisteredOctetsPublicExperiment

/-! # Same-run read transport after account registration -/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer CanonicalFourSlot Socket MultiEnrollmentPreNonce

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

private abbrev AccountSetup := BLSScalar × Nat
variable {G1 RawOut Out State Nonce : Type} {L limbs : Nat} {cfg : TransferConfig}
variable {Id : P256Point → AccountSetup → Type} [SampleableType Nonce]
variable (registry : ∀ Q, Q ≠ 0 → ∀ c, PresentationEnrollmentRegistry (Id Q c) L cfg.bx limbs)
variable (word payload : ByteArray) (issuers : AccountSetup → Issuer BLSScalar G1 L)
variable (pre : ∀ c Q, Pre (Id := Id Q c) (G1 := G1) (L := L) (State := State) (issuers c).PK)

/-- The actual public reader and the decorated-wallet reader have the same
law after the same account word, issuer domain and signing key are set up. -/
theorem mixedRegisteredOctetsTargetAuthentication_publication_law
    (plan : RawOut → List (List ByteArray)) (wire : RawOut → List (List Nat) → Out)
    (read : ∀ c, (issuers c).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (wallet : AccountSetup → State → Nonce → P256Point → OracleComp Client RawOut) (cache : Cache) :
    runMixedPublic (mixedRegisteredOctetsTargetAuthentication (cfg := cfg) registry word payload issuers
      (fun c pk n => readAfterDisclosurePublication plan wire (read c pk n)) pre wallet) cache =ᵈ
    runMixedPublic (mixedRegisteredOctetsTargetAuthentication (cfg := cfg) registry word payload issuers read pre
      (fun c st n Q => publishedDisclosureWallet plan wire (wallet c st n Q))) cache := by
  let source := fun c pk n => readAfterDisclosurePublication plan wire (read c pk n)
  let published := fun c st n Q => publishedDisclosureWallet plan wire (wallet c st n Q)
  obtain ⟨ftSource, actual⟩ := mixedRegisteredOctetsTargetAuthentication_law (cfg := cfg) registry word payload issuers
    source pre wallet cache
  obtain ⟨ftPublished, augmented⟩ := mixedRegisteredOctetsTargetAuthentication_law (cfg := cfg) registry word payload issuers
    read pre published cache
  let keys := ftSource ∪ ftPublished
  have left := actual keys Finset.subset_union_left
  have right := augmented keys Finset.subset_union_right
  refine left.symm.trans (EvalDistEq.trans ?_ right)
  apply _root_.EvalDistEq.bind_right
  intro e
  apply _root_.EvalDistEq.bind_right
  intro d
  dsimp only [source, published]
  simp only [registeredAccountSource, provisionRegisteredAccount, multiEnrolledReadVerifier,
    withMultiEnrollment, originalReadVerifier_publication]
  exact EvalDistEq.rfl

private theorem originalReadVerifier_mono_response (table : ByteArray → BindingDigest)
    (secret : P256Scalar) (sh : ByteArray → Prefix128) (wallet : OracleComp Client Out)
    (readFull readSelected : Out → OracleComp VerifierReads (Option ByteArray))
    (included : ∀ observed o m, evalVerifierReads table observed (readFull o) = some m →
      evalVerifierReads table observed (readSelected o) = some m) :
    adv (simulateQ (Signing.Table.fixed table) (originalReadVerifier secret sh wallet [] readFull)) ≤
      adv (simulateQ (Signing.Table.fixed table) (originalReadVerifier secret sh wallet [] readSelected)) := by
  simp only [adv, originalReadVerifier, simulateQ_bind, Signing.simulateQ_fixed_liftCoins,
    runVerifierReads_fixed, pure_bind, simulateQ_pure]
  apply prEvent_bind_mono_of_forall_le
  intro x
  apply prEvent_bind_mono_of_forall_le
  intro z
  let observed := joinedShake sh x.1
  let full := evalVerifierReads table observed (readFull z.1.1)
  let selected := evalVerifierReads table observed (readSelected z.1.1)
  change Pr{let b ← pure (sourceUnsigned z.1.2 full)}[b = true] ≤
    Pr{let b ← pure (sourceUnsigned z.1.2 selected)}[b = true]
  cases h : full with
  | none => simp [sourceUnsigned]
  | some m => rw [show selected = some m from included observed z.1.1 m h]

private theorem registeredAccountSource_mono_response (Q : P256Point) (nonzero : Q ≠ 0)
    (readFull readSelected : ∀ c, (issuers c).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (secret : P256Scalar) (sh : ByteArray → Prefix128)
    (wallet : AccountSetup → State → Nonce → P256Point → OracleComp Client Out) (cache : Cache)
    (included : ∀ c (k : (issuers c).K) n table shake o m,
      (∀ key digest, cache key = some digest → table key = digest) →
      c = run (registeredAccountRead word payload) table →
      evalVerifierReads table shake (readFull c ((issuers c).pk k) n o) = some m →
      evalVerifierReads table shake (readSelected c ((issuers c).pk k) n o) = some m) :
    let full := registeredAccountSource (cfg := cfg) (registry Q nonzero) issuers (fun c => pre c Q)
      word payload readFull secret sh wallet
    let selected := registeredAccountSource (cfg := cfg) (registry Q nonzero) issuers (fun c => pre c Q)
      word payload readSelected secret sh wallet
    adv (Prod.fst <$> runPublic full cache) ≤ adv (Prod.fst <$> runPublic selected cache) := by
  intro full selected
  apply lazy_adv_mono_of_fixed_from full selected cache
  intro table known
  simp only [adv, full, selected, registeredAccountSource, provisionRegisteredAccount_fixed, simulateQ_bind,
    multiEnrolledReadVerifier, withMultiEnrollment, Signing.simulateQ_fixed_liftCoins]
  apply prEvent_bind_mono_of_forall_le
  intro k
  apply prEvent_bind_mono_of_forall_le
  intro z
  let c := run (registeredAccountRead word payload) table
  exact originalReadVerifier_mono_response table secret sh _ _ _
    (fun shake o m => included c k z.2 table shake o m known rfl)

/-- Extra full-source checks may veto acceptance on the shared table. A
same-message projection preserves the level of original physical freshness
because both readers score the same signing history. -/
theorem mixedRegisteredOctetsTargetAuthentication_mono_of_response
    (readFull readSelected : ∀ c, (issuers c).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (wallet : AccountSetup → State → Nonce → P256Point → OracleComp Client Out) (cache : Cache)
    (included : ∀ c (k : (issuers c).K) n table shake o m,
      (∀ key digest, cache key = some digest → table key = digest) →
      c = run (registeredAccountRead word payload) table →
      evalVerifierReads table shake (readFull c ((issuers c).pk k) n o) = some m →
      evalVerifierReads table shake (readSelected c ((issuers c).pk k) n o) = some m) :
    adv (runMixedPublic (mixedRegisteredOctetsTargetAuthentication (cfg := cfg) registry word payload issuers
      readFull pre wallet) cache) ≤
    adv (runMixedPublic (mixedRegisteredOctetsTargetAuthentication (cfg := cfg) registry word payload issuers
      readSelected pre wallet) cache) := by
  obtain ⟨ftFull, lawFull⟩ := mixedRegisteredOctetsTargetAuthentication_law (cfg := cfg) registry word payload issuers
    readFull pre wallet cache
  obtain ⟨ftSelected, lawSelected⟩ := mixedRegisteredOctetsTargetAuthentication_law (cfg := cfg) registry word payload issuers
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
  exact registeredAccountSource_mono_response (cfg := cfg) registry word payload issuers pre
    Q (smul_ne_zero d.property p256Generator_ne_zero) readFull readSelected d.val
    (exteriorShakeTable keys e) wallet cache included

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
