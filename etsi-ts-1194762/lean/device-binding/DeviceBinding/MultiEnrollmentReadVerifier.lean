-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MultiEnrollmentPreNonce
import DeviceBinding.ProvisionedEnrollmentAuthenticationRead

/-! # The public SHA experiment with multi-enrollment pre-issuance

The public domain is expanded before key generation and credential issuance.
All admitted owners use the same issuer. After the typed caller finishes, its
state and a fresh nonce are passed to the wallet. The original wallet, device
signer and source verifier then use the existing shared public SHA execution.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer Rewinding
open CanonicalFourSlot Socket MultiEnrollmentPreNonce

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {Id G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (registry : PresentationEnrollmentRegistry Id L cfg.bx limbs)

/-- The actual issuer generates a key, answers the typed pre-nonce caller,
then samples the verifier nonce. The public continuation gets only the caller's
state, nonce and public data made available through its declared interface. -/
noncomputable def withMultiEnrollment {A : Type} (I : Issuer BLSScalar G1 L)
    (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
    (use : I.K → State → Nonce → OracleComp Raw A) : OracleComp Raw A := do
  let k ← liftComp I.keyGen Raw
  let z ← liftComp (MultiEnrollmentPreNonce.preNonceDraw registry I k pre (Nonce := Nonce)) Raw
  use k z.1.1 z.2

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- A continuation that only reads the caller state runs unchanged through the
ordinary issuer adapter. The complete flat issuer log remains available there. -/
theorem withMultiEnrollment_eq_standard {A : Type} (I : Issuer BLSScalar G1 L)
    (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
    (Q : P256Point) (use : I.K → State → Nonce → OracleComp Raw A) :
    withMultiEnrollment registry I pre use = (do
      let k ← liftComp I.keyGen Raw
      let z ← liftComp (CanonicalFourSlot.preNonceDraw I k Q (Fin.elim0 : Fin 0 → Fin L) []
        (fun pk _ => Prod.fst <$> route registry (I.dom pk) (pre pk registry.publicKey) [])) Raw
      use k z.1.1 z.2) := by
  unfold withMultiEnrollment
  apply bind_congr
  intro k
  rw [← preNonceDraw_flatten_eq_standard registry I k Q pre, liftComp_map, bind_map_left]

/-- The actual source verifier with arbitrary enrolled credentials and the
original log of the honest target device's signing endpoint. -/
noncomputable def multiEnrolledReadVerifier (I : Issuer BLSScalar G1 L)
    (read : I.PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) : OracleComp Raw Bool :=
  withMultiEnrollment registry I pre fun k st n =>
    originalReadVerifier secret outsideShake (wallet st n (secret • p256Generator)) log (read (I.pk k) n)

/-- The SHA issuer-domain expansion, BBS issuance, wallet, and original read
verifier are composed as one program on the public table. -/
noncomputable def provisionedMultiEnrolledReadVerifier (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (pre : ∀ d, Pre (Id := Id) (G1 := G1) (L := L) (State := State) (issuers d).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) : OracleComp Raw Bool :=
  provisionIssuer payload fun d =>
    multiEnrolledReadVerifier registry (issuers d) (read d) secret outsideShake (pre d) wallet log

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- The ordinary shared-table read verifier with a forwarded typed caller is
the actual multi-enrollment source program. -/
theorem provisionedMultiEnrolledReadVerifier_eq_standard
    (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (pre : ∀ d, Pre (Id := Id) (G1 := G1) (L := L) (State := State) (issuers d).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) :
    provisionedMultiEnrolledReadVerifier registry payload issuers read secret outsideShake pre wallet log =
      provisionedEnrolledReadVerifier payload issuers read secret outsideShake (Fin.elim0 : Fin 0 → Fin L) []
        (fun d pk _ => Prod.fst <$> route registry ((issuers d).dom pk) (pre d pk registry.publicKey) []) wallet log := by
  simp only [provisionedMultiEnrolledReadVerifier, provisionedEnrolledReadVerifier, multiEnrolledReadVerifier]
  apply congrArg (provisionIssuer payload)
  funext d
  exact withMultiEnrollment_eq_standard registry (issuers d) (pre d) (secret • p256Generator) _

variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
local notation "Obs" O => InnerDigestNative.Observation O limbs cfg.reps

/-- The registered score for the original wallet, with the same actual typed
issuer prelude. Include any public target-selector check in the verifier. -/
noncomputable def multiEnrolledRawScore
    (v : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (v n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128)
    (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) : OracleComp Raw Bool :=
  withMultiEnrollment registry I pre fun k st n =>
    originalRawScore (profile := profile) pg (v n) secret outsideShake (parsed n)
      (wallet st n (secret • p256Generator)) log
      (registeredScore (profile := profile) pg (v n) GT HT valid k schemaWidth (encodeNonce n))

/-- On a fixed public SHA table, the raw score is exactly the registered
original experiment after the actual typed issue log and nonce were drawn. -/
theorem multiEnrolledRawScore_fixed
    (v : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (v n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128)
    (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (table : ByteArray → BindingDigest) :
    simulateQ (Signing.Table.fixed table)
      (multiEnrolledRawScore (profile := profile) registry pg v parsed encodeNonce GT HT valid schemaWidth
        secret outsideShake pre wallet log) =ᵈ (do
      let k ← I.keyGen
      let z ← MultiEnrollmentPreNonce.preNonceDraw registry I k pre
      let score := registeredScore (profile := profile) pg (v z.2) GT HT valid k schemaWidth (encodeNonce z.2)
      firstGood (fun _ => score) <$> observedExperiment (profile := profile) pg (v z.2) secret table
        outsideShake (wallet z.1.1 z.2 (secret • p256Generator)) (parsed z.2) log) := by
  simp only [multiEnrolledRawScore, withMultiEnrollment, simulateQ_bind, Signing.simulateQ_fixed_liftCoins]
  apply _root_.EvalDistEq.bind_right
  intro k
  apply _root_.EvalDistEq.bind_right
  intro z
  exact originalRawScore_fixed (profile := profile) pg (v z.2) table secret outsideShake (parsed z.2) _ log _

/-- Additional read-only checks in the source verifier may inspect more public
addresses. An accepted source execution is counted by the registered score on
the same issuer key, typed issuance execution, nonce, wallet and public table. -/
theorem multiEnrolledReadVerifier_le_score
    (v : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (v n)) (encodeNonce : Nonce → ByteArray)
    (read : I.PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128)
    (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) (initial : Cache)
    (sound : ∀ k n table sh o l m,
      (∀ key digest, initial key = some digest → table key = digest) →
      evalVerifierReads table sh (read (I.pk k) n o) = some m → Signing.MessageFresh l m →
      registeredScore (profile := profile) pg (v n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (v n) table sh (parsed n) o,l) = true) :
    let source := multiEnrolledReadVerifier registry I read secret outsideShake pre wallet log
    let score := multiEnrolledRawScore (profile := profile) registry pg v parsed encodeNonce GT HT valid schemaWidth
      secret outsideShake pre wallet log
    adv (Prod.fst <$> runPublic source initial) ≤ adv (Prod.fst <$> runPublic score initial) := by
  intro source score
  apply lazy_adv_mono_of_fixed_from source score initial
  intro table known
  simp only [adv, source, score, multiEnrolledReadVerifier, multiEnrolledRawScore, withMultiEnrollment,
    simulateQ_bind, Signing.simulateQ_fixed_liftCoins]
  apply prEvent_bind_mono_of_forall_le
  intro k
  apply prEvent_bind_mono_of_forall_le
  intro z
  exact originalReadVerifier_le_score_fixed (profile := profile) pg (v z.2) (parsed z.2) _
    secret outsideShake log _ _ table (fun sh o l m => sound k z.2 table sh o l m known)

/-- The provisioned source read event is bounded by the padded registered
score. Both sides preserve real multi-enrollment issuance and share the same
public table, including any cached reply supplied before domain expansion. -/
theorem provisionedMultiEnrolledReadVerifier_le_padded
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (original : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (originalParsed : ∀ d n, ParsedBindingTail pg (original d n))
    (v : ∀ d, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (v d n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d, (issuers d).K → Nonce → (Obs Out) × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128)
    (pre : ∀ d, Pre (Id := Id) (G1 := G1) (L := L) (State := State) (issuers d).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) (initial : Cache)
    (point : ∀ d k n table sh o l,
      (∀ key digest, initial key = some digest → table key = digest) →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      registeredScore (profile := profile) pg (v d n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (v d n) table sh (parsed d n) (o,padAnswer table pad),l) =
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l))
    (sound : ∀ d k n table sh o l m,
      (∀ key digest, initial key = some digest → table key = digest) →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      evalVerifierReads table sh (read d ((issuers d).pk k) n o) = some m → Signing.MessageFresh l m →
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l) = true) :
    let source := provisionedMultiEnrolledReadVerifier registry payload issuers read secret outsideShake pre wallet log
    let padded := provisionIssuer payload fun d => multiEnrolledRawScore (profile := profile) registry pg (v d) (parsed d)
      encodeNonce GT HT valid schemaWidth secret outsideShake (pre d) (fun st n Q => padWallet pad (wallet st n Q)) log
    adv (Prod.fst <$> runPublic source initial) ≤ adv (Prod.fst <$> runPublic padded initial) := by
  intro source padded
  apply lazy_adv_mono_of_fixed_from source padded initial
  intro table known
  simp only [adv, source, padded, provisionedMultiEnrolledReadVerifier, provisionIssuer, simulateQ_bind, nativeExpand_fixed,
    pure_bind, multiEnrolledReadVerifier, multiEnrolledRawScore, withMultiEnrollment, Signing.simulateQ_fixed_liftCoins]
  apply prEvent_bind_mono_of_forall_le
  intro k
  apply prEvent_bind_mono_of_forall_le
  intro z
  let d := bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag))
  let originalWallet := wallet z.1.1 z.2 (secret • p256Generator)
  have law := originalRawScore_pad (profile := profile) pg pad (original d z.2) (v d z.2)
    (originalParsed d z.2) (parsed d z.2) originalWallet secret outsideShake log (selected d k z.2)
    (registeredScore (profile := profile) pg (v d z.2) GT HT valid k schemaWidth (encodeNonce z.2))
    table (fun sh o l => point d k z.2 table sh o l known rfl)
  change _ ≤ adv (simulateQ (Signing.Table.fixed table) (originalRawScore (profile := profile) pg (v d z.2)
    secret outsideShake (parsed d z.2) (padWallet pad originalWallet) log
    (registeredScore (profile := profile) pg (v d z.2) GT HT valid k schemaWidth (encodeNonce z.2))))
  rw [law]
  exact originalReadVerifier_le_score_fixed (profile := profile) pg (original d z.2) (originalParsed d z.2)
    originalWallet secret outsideShake log _ (selected d k z.2) table (fun sh o l m => sound d k z.2 table sh o l m known rfl)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
