-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RandomProvisionedAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Independent initial coins do not alter the initially available public SHA cache. -/
theorem runPublic_independent_prelude {E A : Type} (draw : ProbComp E) (next : E → OracleComp Raw A)
    (cache : Cache) :
    Prod.fst <$> runPublic (liftComp draw Raw >>= next) cache =
      (draw >>= fun e => Prod.fst <$> runPublic (next e) cache) := by
  have runBind : runPublic (liftComp draw Raw >>= next) cache =
      runPublic (liftComp draw Raw) cache >>= fun z => runPublic (next z.1) z.2 := by
    simp only [runPublic, simulateQ_bind, StateT.run_bind]
  rw [runBind, runPublic_lift_draw, bind_map_left, map_bind]

variable {E G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (pg : PedGens G1)

/-- Independently presample an exterior SHAKE table from a finite ensemble.
The numeric auth bound and six named games average over this draw and the
random device key, with a single finite public SHA footprint. -/
theorem random_provisioned_read_authentication_externalShake [DecidableEq G1] [DecidableEq Tom] [Fintype E]
    (draw : ProbComp E) (outsideShake : E → ByteArray → Prefix128)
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
    (point : ∀ d k n table sh o l,
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      registeredScore (profile := profile) pg (verifier d n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (verifier d n) table sh (parsed d n) (o,padAnswer table pad),l) =
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l))
    (sound : ∀ d k n table sh o l m,
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      evalVerifierReads table sh (read d ((issuers d).pk k) n o) = some m →
      Signing.MessageFresh l m →
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l) = true) :
    let padded := fun st n Q => padWallet pad (wallet st n Q)
    let roles := Fintype.card (PARoles profile)
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let publicErr := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    let err := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + provisionedEnrollmentCollisionLoss limbs cost roles T U V
    let actual := liftComp draw Raw >>= fun e =>
      randomProvisionedRead payload issuers read width (outsideShake e) signedIndex pre wallet
    let p := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let g := EnrollmentTrials.average draw (fun e => EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun k : EnrollmentSecret =>
        (provisionedEnrollmentTrials (profile := profile) pg payload keys issuers verifier parsed encodeNonce
          GT HT valid schemaWidth k.val (outsideShake e) (signingKeyEnrollment cfg.bx width k)
          signedIndex pre padded fallback T U V sg).named))
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat)) := by
  intro padded roles cost publicErr err actual p
  let accept := fun e => Prod.fst <$> runPublic
    (randomProvisionedRead payload issuers read width (outsideShake e) signedIndex pre wallet) (fun _ => none)
  let games := fun keys e => EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun k : EnrollmentSecret =>
    (provisionedEnrollmentTrials (profile := profile) pg payload keys issuers verifier parsed encodeNonce
      GT HT valid schemaWidth k.val (outsideShake e) (signingKeyEnrollment cfg.bx width k)
      signedIndex pre padded fallback T U V sg).named)
  let fixed := fun e keys => (adv (accept e)).toReal ^ 2 ≤ ((qG+1 : Nat) : ℝ) *
    ((min 1 ((games keys e).recovery err)).toReal + (games keys e).issuer + publicErr + (adv (accept e)).toReal / (2^128 : Nat))
  have all : ∀ e, ∃ footprint : Finset ByteArray, ∀ keys, footprint ⊆ keys → fixed e keys := by
    intro e
    exact random_provisioned_read_authentication (profile := profile) pg payload pad fits issuers original originalParsed
      verifier parsed encodeNonce read selected GT HT valid schemaWidth width (outsideShake e) signedIndex pre wallet
      fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V sg hsg domOK coreDecoded positions framed point sound
  obtain ⟨ft, covers⟩ := commonEnrollmentFootprint fixed all
  refine ⟨ft, fun keys incl => ?_⟩
  dsimp only [p, actual]
  rw [runPublic_independent_prelude]
  exact averageEnrollmentQuadratic draw accept (games keys) ((qG+1 : Nat) : ℝ) (2^128 : Nat)
    publicErr err (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le qG)) (by positivity)
    (by unfold publicErr selectedEnrollmentPublicError; positivity) (fun e _ => covers keys incl e)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
