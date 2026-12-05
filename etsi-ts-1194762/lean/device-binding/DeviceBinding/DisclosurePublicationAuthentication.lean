-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DisclosurePublication
import DeviceBinding.MixedProvisionedAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

variable {G1 Tom RawOut Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (pg : PedGens G1)

/-- The numeric bound for the original raw wallet and its read-only verifier,
which maps the disclosed OCTETS values itself. Only the reduction's wallet
charges these public mappings to its per-pass SHA budget. -/
theorem random_provisioned_read_authentication_disclosurePublication [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (original : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (originalParsed : ∀ d n, ParsedBindingTail pg (original d n))
    (verifier : ∀ d, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verifier d n)) (encodeNonce : Nonce → ByteArray)
    (plan : RawOut → List (List ByteArray)) (wire : RawOut → List (List Nat) → Out)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d, (issuers d).K → Nonce → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client RawOut) (fallback : ByteArray)
    (qH qG s D : Nat) (entries : ∀ o, disclosureCount (plan o) ≤ D)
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
    let charged := fun st n Q => publishedDisclosureWallet plan wire (wallet st n Q)
    let padded := fun st n Q => padWallet pad (charged st n Q)
    let roles := Fintype.card (PARoles profile)
    let cost := qH + 3*D + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let publicErr := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    let err := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + provisionedEnrollmentCollisionLoss limbs cost roles T U V
    let actual := mixedRandomProvisionedRead payload issuers
      (fun a pk n => readAfterDisclosurePublication plan wire (read a pk n)) width signedIndex pre wallet
    let p := (adv (runMixedPublic actual (fun _ => none))).toReal
    ∃ shakeFootprint : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, shakeFootprint ⊆ shakeKeys →
    ∃ shaFootprint : Finset ByteArray, ∀ shaKeys : Finset ByteArray, shaFootprint ⊆ shaKeys →
      let g := EnrollmentTrials.average ($ᵗ (↥shakeKeys → Prefix128)) (fun e =>
        EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun k : EnrollmentSecret =>
          (provisionedEnrollmentTrials (profile := profile) pg payload shaKeys issuers verifier parsed encodeNonce
            GT HT valid schemaWidth k.val (exteriorShakeTable shakeKeys e) (signingKeyEnrollment cfg.bx width k)
            signedIndex pre padded fallback T U V sg).named))
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat)) := by
  intro charged padded roles cost publicErr err actual p
  have budget (d : EnrollmentSecret) (st : State) (n : Nonce) :=
    publishedDisclosureWallet_budget plan wire (wallet st n (d.val • p256Generator)) qH qG s D
      (shaBudget d st n) (shakeBudget d st n) (signBudget d st n) entries
  obtain ⟨ftShake,bound⟩ := random_provisioned_read_authentication_lazyPublic (profile := profile) pg payload pad fits
    issuers original originalParsed verifier parsed encodeNonce read selected GT HT valid schemaWidth width signedIndex pre
    charged fallback (qH + 3*D) qG s (fun d st n => (budget d st n).2.2) (fun d st n => (budget d st n).1)
    (fun d st n => (budget d st n).2.1) ht hx T U hb V sg hsg domOK coreDecoded positions framed point sound
  let reduction := mixedRandomProvisionedRead payload issuers read width signedIndex pre charged
  have law := (mixedRandomProvisionedRead_publication_law payload issuers plan wire read width signedIndex
    pre wallet (fun _ => none)).prEvent_eq (· = true)
  change adv (runMixedPublic actual (fun _ => none)) = adv (runMixedPublic reduction (fun _ => none)) at law
  have rate : p = (adv (runMixedPublic reduction (fun _ => none))).toReal := congrArg ENNReal.toReal law
  rw [rate]
  exact ⟨ftShake, bound⟩

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
