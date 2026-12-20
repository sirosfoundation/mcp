-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ProvisionedEnrollmentAuthenticationNumeric
import DeviceBinding.ProvisionedRandomRead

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

/-- The probability of a fresh accepted target in the original byte verifier.
One hidden uniform nonzero device key determines enrollment and all signing.
The actual domain is recomputed before issuance on the shared SHA table. -/
theorem random_provisioned_read_authentication [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (original : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (originalParsed : ∀ d n, ParsedBindingTail pg (original d n))
    (verifier : ∀ d, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verifier d n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d, (issuers d).K → Nonce → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (outsideShake : ByteArray → Prefix128)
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
    let p := (adv (Prod.fst <$> runPublic (randomProvisionedRead payload issuers read width outsideShake
      signedIndex pre wallet) (fun _ => none))).toReal
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let g := EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun k : EnrollmentSecret =>
        (provisionedEnrollmentTrials (profile := profile) pg payload keys issuers verifier parsed encodeNonce
          GT HT valid schemaWidth k.val outsideShake (signingKeyEnrollment cfg.bx width k)
          signedIndex pre padded fallback T U V sg).named)
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat)) := by
  intro padded roles cost publicErr err p
  let accept := fun k : EnrollmentSecret => Prod.fst <$> runPublic
    (provisionedEnrolledReadVerifier payload issuers read k.val outsideShake signedIndex
      (signingKeyEnrollment cfg.bx width k).issuedLimbs pre wallet []) (fun _ => none)
  let games := fun keys (k : EnrollmentSecret) =>
    (provisionedEnrollmentTrials (profile := profile) pg payload keys issuers verifier parsed encodeNonce
      GT HT valid schemaWidth k.val outsideShake (signingKeyEnrollment cfg.bx width k) signedIndex pre padded
      fallback T U V sg).named
  let fixed := fun (k : EnrollmentSecret) keys =>
    (adv (accept k)).toReal ^ 2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 ((games keys k).recovery err)).toReal +
      (games keys k).issuer + publicErr + (adv (accept k)).toReal / (2^128 : Nat))
  have all : ∀ k : EnrollmentSecret, ∃ footprint : Finset ByteArray, ∀ keys, footprint ⊆ keys → fixed k keys := by
    intro k
    exact provisioned_selected_read_authentication_numeric (profile := profile) pg payload pad fits issuers original originalParsed verifier parsed
      encodeNonce read selected GT HT valid schemaWidth k.val k.property outsideShake (signingKeyEnrollment cfg.bx width k)
      signedIndex pre wallet fallback qH qG s (signBudget k) (shaBudget k) (shakeBudget k)
      ht hx T U hb V sg hsg domOK coreDecoded positions framed point sound
  obtain ⟨ft, covers⟩ := commonEnrollmentFootprint fixed all
  refine ⟨ft, fun keys incl => ?_⟩
  dsimp only [p]
  rw [randomProvisionedRead_eq]
  exact averageEnrollmentQuadratic (Signing.sampleSigningKey P256Scalar) accept (games keys)
    ((qG+1 : Nat) : ℝ) (2^128 : Nat) publicErr err (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le qG))
    (by positivity) (by unfold publicErr selectedEnrollmentPublicError; positivity) (fun k _ => covers keys incl k)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
