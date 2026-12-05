-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.EnrolledReadVerifier
import DeviceBinding.ProvisionedIssuerExecution

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer Rewinding
open CanonicalFourSlot Socket

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem provisionedFixedReads {A : Type} (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp VerifierReads A) :
    simulateQ (Signing.Table.fixed table) (runVerifierReads shake P) = pure (evalVerifierReads table shake P) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q next ih =>
    cases q with
    | inl k =>
      simpa [runVerifierReads, evalVerifierReads, raw, Signing.Table.fixed, simulateQ_bind, simulateQ_spec_query]
        using ih (table k)
    | inr k =>
      simpa [runVerifierReads, evalVerifierReads, simulateQ_bind, simulateQ_spec_query] using ih (shake k)

private theorem provisionedSourceUnsigned_iff (log : SigningLog) (reply : Option ByteArray) :
    sourceUnsigned log reply = true ↔ ∃ m, reply = some m ∧ Signing.MessageFresh log m := by
  classical
  cases reply <;> simp [sourceUnsigned]

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
local notation "Obs" O => InnerDigestNative.Observation O limbs cfg.reps

omit [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem provisionedOriginalRead_le (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (pv : ParsedBindingTail pg v) (wallet : OracleComp Client Out)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (log : SigningLog)
    (read : Out → OracleComp VerifierReads (Option ByteArray)) (selected : (Obs Out) × SigningLog → Bool)
    (table : ByteArray → BindingDigest)
    (sound : ∀ sh o l m, evalVerifierReads table sh (read o) = some m → Signing.MessageFresh l m →
      selected (fixedObservation (profile := profile) pg v table sh pv o,l) = true) :
    adv (simulateQ (Signing.Table.fixed table) (originalReadVerifier secret outsideShake wallet log read)) ≤
    adv (simulateQ (Signing.Table.fixed table) (originalRawScore (profile := profile) pg v secret outsideShake
      pv wallet log selected)) := by
  simp only [adv, originalReadVerifier, originalRawScore, simulateQ_bind, Signing.simulateQ_fixed_liftCoins,
    compileFixed, simulateQ_pure, provisionedFixedReads, pure_bind]
  apply prEvent_bind_mono_of_forall_le
  intro x
  let sh := joinedShake outsideShake x.1
  let f := fixedObservation (profile := profile) pg v table sh pv
  have law := fixedOriginalMap table sh wallet (observePublicPass (profile := profile) pg v pv wallet)
    f (observedPass_fixed (profile := profile) pg v table sh pv wallet)
  simp only [sh] at law
  rw [law]
  simp only [simulateQ_map, StateT.run_map, bind_map_left, attachLog]
  apply prEvent_bind_mono_of_forall_le
  intro z
  let a := evalVerifierReads table sh (read z.1.1)
  by_cases ok : sourceUnsigned z.1.2 a = true
  · obtain ⟨msg, accepted, fresh⟩ := (provisionedSourceUnsigned_iff _ _).mp ok
    have target : selected (f z.1.1,z.1.2) = true := sound sh z.1.1 z.1.2 msg accepted fresh
    change Pr{let b ← pure (sourceUnsigned z.1.2 a)}[b = true] ≤ Pr{let b ← pure (selected (f z.1.1,z.1.2))}[b = true]
    simp [ok, target]
  · have off : sourceUnsigned z.1.2 a = false := Bool.eq_false_iff.mpr ok
    change Pr{let b ← pure (sourceUnsigned z.1.2 a)}[b = true] ≤ _
    simp [off]

variable [SampleableType Nonce]

/-- Read the issuer domain from the same public table that is subsequently used for
issuance, the original wallet, and the post-wallet verifier. The verifier returns
its exact target bytes, whose freshness is tested against the original signing log. -/
noncomputable def provisionedEnrolledReadVerifier (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) : OracleComp Raw Bool :=
  provisionIssuer payload fun d =>
    enrolledReadVerifier (issuers d) (read d) secret outsideShake signedIndex issuedLimbs (pre d) wallet log

/-- A source byte verifier implies the padded selected score on the same
provisioned domain, issuer key, nonce, wallet output, and physical signing log. -/
theorem provisionedEnrolledReadVerifier_le_padded_from
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (original : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (originalParsed : ∀ d n, ParsedBindingTail pg (original d n))
    (verifier : ∀ d, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verifier d n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d, (issuers d).K → Nonce → (Obs Out) × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (initial : Cache)
    (point : ∀ d k n table sh o l,
      (∀ key digest, initial key = some digest → table key = digest) →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      registeredScore (profile := profile) pg (verifier d n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (verifier d n) table sh (parsed d n) (o,padAnswer table pad),l) =
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l))
    (sound : ∀ d k n table sh o l m,
      (∀ key digest, initial key = some digest → table key = digest) →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      evalVerifierReads table sh (read d ((issuers d).pk k) n o) = some m →
      Signing.MessageFresh l m →
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l) = true)
    :
    let source := provisionedEnrolledReadVerifier payload issuers read secret outsideShake signedIndex issuedLimbs pre wallet log
    let padded := provisionIssuer payload fun d => enrolledRawScore (profile := profile) pg (verifier d) (parsed d) encodeNonce
      GT HT valid schemaWidth secret outsideShake signedIndex issuedLimbs (pre d) (fun st n Q => padWallet pad (wallet st n Q)) log
    adv (Prod.fst <$> runPublic source initial) ≤ adv (Prod.fst <$> runPublic padded initial) := by
  intro source padded
  apply lazy_adv_mono_of_fixed_from source padded initial
  intro table known
  simp only [adv, source, padded, provisionedEnrolledReadVerifier, provisionIssuer, simulateQ_bind, nativeExpand_fixed,
    pure_bind, enrolledReadVerifier, enrolledRawScore, Signing.simulateQ_fixed_liftCoins]
  apply prEvent_bind_mono_of_forall_le
  intro k
  apply prEvent_bind_mono_of_forall_le
  intro z
  let d := bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag))
  let originalWallet := wallet z.1.1 z.2 (secret • p256Generator)
  have law := originalRawScore_pad (profile := profile) pg pad (original d z.2) (verifier d z.2)
    (originalParsed d z.2) (parsed d z.2) originalWallet secret outsideShake log (selected d k z.2)
    (registeredScore (profile := profile) pg (verifier d z.2) GT HT valid k schemaWidth (encodeNonce z.2))
    table (fun sh o l => point d k z.2 table sh o l known rfl)
  change _ ≤ adv (simulateQ (Signing.Table.fixed table) (originalRawScore (profile := profile) pg (verifier d z.2)
    secret outsideShake (parsed d z.2) (padWallet pad originalWallet) log
    (registeredScore (profile := profile) pg (verifier d z.2) GT HT valid k schemaWidth (encodeNonce z.2))))
  rw [law]
  exact provisionedOriginalRead_le (profile := profile) pg (original d z.2) (originalParsed d z.2)
    originalWallet secret outsideShake log _ (selected d k z.2) table (fun sh o l m => sound d k z.2 table sh o l m known rfl)

/-- A source byte verifier implies the padded selected score on the same
provisioned domain, issuer key, nonce, wallet output, and physical signing log. -/
theorem provisionedEnrolledReadVerifier_le_padded
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (original : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (originalParsed : ∀ d n, ParsedBindingTail pg (original d n))
    (verifier : ∀ d, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verifier d n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d, (issuers d).K → Nonce → (Obs Out) × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (point : ∀ d k n table sh o l,
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      registeredScore (profile := profile) pg (verifier d n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (verifier d n) table sh (parsed d n) (o,padAnswer table pad),l) =
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l))
    (sound : ∀ d k n table sh o l m,
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      evalVerifierReads table sh (read d ((issuers d).pk k) n o) = some m →
      Signing.MessageFresh l m →
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l) = true)
    (initial : Cache := fun _ => none) :
    let source := provisionedEnrolledReadVerifier payload issuers read secret outsideShake signedIndex issuedLimbs pre wallet log
    let padded := provisionIssuer payload fun d => enrolledRawScore (profile := profile) pg (verifier d) (parsed d) encodeNonce
      GT HT valid schemaWidth secret outsideShake signedIndex issuedLimbs (pre d) (fun st n Q => padWallet pad (wallet st n Q)) log
    adv (Prod.fst <$> runPublic source initial) ≤ adv (Prod.fst <$> runPublic padded initial) :=
  provisionedEnrolledReadVerifier_le_padded_from (profile := profile) pg payload pad issuers original originalParsed
    verifier parsed encodeNonce read selected GT HT valid schemaWidth secret outsideShake signedIndex issuedLimbs pre wallet log initial
    (fun d k n table sh o l _ => point d k n table sh o l)
    (fun d k n table sh o l m _ => sound d k n table sh o l m)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
