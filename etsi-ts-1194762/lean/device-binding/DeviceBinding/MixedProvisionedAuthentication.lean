-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedPublicShakeExecution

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

/-- The numeric six-game authentication bound for the actual enrolled byte
verifier on independent lazy public SHA-256 and SHAKE tables. The strong and
issuer games retain their existing replay and signing charges. -/
theorem random_provisioned_read_authentication_lazyPublic [DecidableEq G1] [DecidableEq Tom]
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
    let actual := mixedRandomProvisionedRead payload issuers read width signedIndex pre wallet
    let p := (adv (runMixedPublic actual (fun _ => none))).toReal
    ∃ shakeFootprint : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, shakeFootprint ⊆ shakeKeys →
    ∃ shaFootprint : Finset ByteArray, ∀ shaKeys : Finset ByteArray, shaFootprint ⊆ shaKeys →
      let g := EnrollmentTrials.average ($ᵗ (↥shakeKeys → Prefix128)) (fun e =>
        EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun k : EnrollmentSecret =>
          (provisionedEnrollmentTrials (profile := profile) pg payload shaKeys issuers verifier parsed encodeNonce
            GT HT valid schemaWidth k.val (exteriorShakeTable shakeKeys e) (signingKeyEnrollment cfg.bx width k)
            signedIndex pre padded fallback T U V sg).named))
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat)) := by
  intro padded roles cost publicErr err actual p
  obtain ⟨ftShake,shakeLaw⟩ := randomProvisionedRead_lazyPublic_law payload issuers read width signedIndex pre wallet
    (fun _ => none)
  refine ⟨ftShake, fun shakeKeys shakeIncl => ?_⟩
  let draw := $ᵗ (↥shakeKeys → Prefix128)
  let shake := exteriorShakeTable shakeKeys
  let source := liftComp draw Raw >>= fun table =>
    randomProvisionedRead payload issuers read width (shake table) signedIndex pre wallet
  have success := (shakeLaw shakeKeys shakeIncl).prEvent_eq (· = true)
  change adv (Prod.fst <$> runPublic source (fun _ => none)) = adv (runMixedPublic actual (fun _ => none)) at success
  have rate : (adv (Prod.fst <$> runPublic source (fun _ => none))).toReal = p := congrArg ENNReal.toReal success
  obtain ⟨ftSha,bound⟩ := random_provisioned_read_authentication_externalShake (profile := profile) pg draw shake
    payload pad fits issuers original originalParsed verifier parsed encodeNonce read selected GT HT valid schemaWidth
    width signedIndex pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V sg hsg domOK
    coreDecoded positions framed point sound
  refine ⟨ftSha, fun shaKeys shaIncl => ?_⟩
  intro g
  rw [← rate]
  exact bound shaKeys shaIncl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
