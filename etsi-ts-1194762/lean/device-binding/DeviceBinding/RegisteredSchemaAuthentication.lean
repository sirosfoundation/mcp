-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedProvisionedAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (pg : PedGens G1)

/-- The genuine mixed verifier experiment after registration, with six concrete
break games averaged over the enrolled device key and independent exterior SHAKE. -/
theorem random_provisioned_read_authentication_lazyPublic_from_one [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (original : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (originalParsed : ∀ d n, ParsedBindingTail pg (original d n))
    (verifier : ∀ d, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verifier d n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d, (issuers d).K → Nonce → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet st n (k.val • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L)
    (hsg : ∀ a, ∀ n, (verifier a n).core.sg = sg)
    (domOK : ∀ a, ∀ n o, let v := verifier a n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = (issuers a).dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ a, ∀ n o, let v := verifier a n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ a, ∀ k n o, let v := verifier a n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = (issuers a).pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (framed : ∀ a, ∀ k n (o : InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier a n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier a n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (seed : ByteArray) (digest : BindingDigest)
    (point : ∀ d k n table sh o l,
      table seed = digest →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      registeredScore (profile := profile) pg (verifier d n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (verifier d n) table sh (parsed d n) (o,padAnswer table pad),l) =
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l))
    (sound : ∀ d k n table sh o l m,
      table seed = digest →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      evalVerifierReads table sh (read d ((issuers d).pk k) n o) = some m →
      Signing.MessageFresh l m →
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l) = true)
    (outsideBbs : readFirst bbsTag seed = none) (outsideDevice : readRole limbs cfg.reps seed = none) :
    let padded := fun st n Q => padWallet pad (wallet st n Q)
    let roles := Fintype.card (PARoles profile)
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let publicErr := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    let err := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + provisionedEnrollmentCollisionLossFromOne limbs cost roles T U V
    let actual := mixedRandomProvisionedRead payload issuers read width signedIndex pre wallet
    let p := (adv (runMixedPublic actual (Function.update (fun _ => none) seed (some digest)))).toReal
    ∃ shakeFootprint : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, shakeFootprint ⊆ shakeKeys →
    ∃ shaFootprint : Finset ByteArray, ∀ shaKeys : Finset ByteArray, shaFootprint ⊆ shaKeys →
      let g := EnrollmentTrials.average ($ᵗ (↥shakeKeys → Prefix128)) (fun e =>
        EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun k : EnrollmentSecret =>
          (provisionedEnrollmentTrials (profile := profile) pg payload shaKeys issuers verifier parsed encodeNonce
            GT HT valid schemaWidth k.val (exteriorShakeTable shakeKeys e) (signingKeyEnrollment cfg.bx width k)
            signedIndex pre padded fallback T U V sg (fun x => Function.update (bbsOutsideBytes x) seed digest)).named))
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat)) := by
  intro padded roles cost publicErr err actual p
  let cache : Cache := Function.update (fun _ => none) seed (some digest)
  obtain ⟨ftShake,shakeLaw⟩ := randomProvisionedRead_lazyPublic_law payload issuers read width signedIndex pre wallet cache
  refine ⟨ftShake, fun shakeKeys shakeIncl => ?_⟩
  let Exterior := ↥shakeKeys → Prefix128
  let draw := $ᵗ Exterior
  let shake := exteriorShakeTable shakeKeys
  let source := liftComp draw Raw >>= fun table =>
    randomProvisionedRead payload issuers read width (shake table) signedIndex pre wallet
  have success := (shakeLaw shakeKeys shakeIncl).prEvent_eq (· = true)
  change adv (Prod.fst <$> runPublic source cache) = adv (runMixedPublic actual cache) at success
  have rate : (adv (Prod.fst <$> runPublic source cache)).toReal = p := congrArg ENNReal.toReal success
  let accept (e : Exterior) :=
    Prod.fst <$> runPublic (randomProvisionedRead payload issuers read width (shake e) signedIndex pre wallet) cache
  let acceptKey (e : Exterior) (k : EnrollmentSecret) :=
    Prod.fst <$> runPublic (provisionedEnrolledReadVerifier payload issuers read k.val (shake e) signedIndex
      (signingKeyEnrollment cfg.bx width k).issuedLimbs pre wallet []) cache
  let games (keys : Finset ByteArray) (e : Exterior) (k : EnrollmentSecret) :=
    (provisionedEnrollmentTrials (profile := profile) pg payload keys issuers verifier parsed encodeNonce
      GT HT valid schemaWidth k.val (shake e) (signingKeyEnrollment cfg.bx width k) signedIndex pre padded
      fallback T U V sg (fun x => Function.update (bbsOutsideBytes x) seed digest)).named
  let Q : ℝ := ((qG+1 : Nat) : ℝ)
  let N : ℝ := (2^128 : Nat)
  let goal (g : EnrollmentTrials) (rate : ℝ) : Prop :=
    rate^2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + rate / N)
  let slice (z : Exterior × EnrollmentSecret) (keys : Finset ByteArray) :=
    goal (games keys z.1 z.2) (adv (acceptKey z.1 z.2)).toReal
  have localBound (z : Exterior × EnrollmentSecret) :
      ∃ footprint : Finset ByteArray, ∀ keys, footprint ⊆ keys → slice z keys :=
    provisioned_selected_read_authentication_numeric_from_one (profile := profile) pg payload pad fits
      issuers original originalParsed verifier parsed encodeNonce read selected GT HT valid schemaWidth z.2.val z.2.property
      (shake z.1) (signingKeyEnrollment cfg.bx width z.2) signedIndex pre wallet fallback qH qG s
      (signBudget z.2) (shaBudget z.2) (shakeBudget z.2) ht hx T U hb V sg hsg domOK coreDecoded positions framed
      seed digest point sound outsideBbs outsideDevice
  obtain ⟨ftSha, covers⟩ := commonEnrollmentFootprint slice localBound
  refine ⟨ftSha, fun shaKeys incl => ?_⟩
  intro g
  let key := Signing.sampleSigningKey P256Scalar
  have qOne : 1 ≤ Q := by
    unfold Q
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le qG)
  have nNonnegative : 0 ≤ N := by unfold N; positivity
  have errorNonnegative : 0 ≤ publicErr := by unfold publicErr selectedEnrollmentPublicError; positivity
  have averaged (e : Exterior) : goal (EnrollmentTrials.average key (games shaKeys e)) (adv (accept e)).toReal := by
    change goal (EnrollmentTrials.average key (games shaKeys e))
      (adv (Prod.fst <$> runPublic (randomProvisionedRead payload issuers read width (shake e) signedIndex pre wallet) cache)).toReal
    rw [randomProvisionedRead_eq]
    exact averageEnrollmentQuadratic key (acceptKey e) (games shaKeys e) Q N publicErr err
      qOne nNonnegative errorNonnegative (fun k _ => covers shaKeys incl (e,k))
  have actualRate : p = (adv (draw >>= accept)).toReal := by
    rw [← rate]
    dsimp only [source]
    rw [runPublic_independent_prelude]
  rw [actualRate]
  exact averageEnrollmentQuadratic draw accept
    (fun e => EnrollmentTrials.average key (games shaKeys e)) Q N publicErr err
    qOne nNonnegative errorNonnegative (fun e _ => averaged e)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
