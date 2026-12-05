-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ProvisionedEnrollmentGames
import DeviceBinding.DomainSetupBudgetQuadratic

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (pg : PedGens G1)

/-- The selected verifier's registered score, with the BBS domain provisioned
before issuance on the same public table. The retained replay event appears
explicitly on the right, with its three BBS alternatives. -/
theorem provisioned_read_quadratic (payload : ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuer : Nat → Issuer BLSScalar G1 L)
    (verifier : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuer d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verifier d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ d, (issuer d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (qH qG : Nat)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L)
    (hsg : ∀ a, ∀ n, (verifier a n).core.sg = sg)
    (domOK : ∀ a, ∀ n o, let v := verifier a n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = (issuer a).dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ a, ∀ n o, let v := verifier a n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ a, ∀ k n o, let v := verifier a n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = (issuer a).pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (framed : ∀ a, ∀ k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier a n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier a n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size) :
    let program := fun d => enrolledRawScore (profile := profile) pg (verifier d) (parsed d) encodeNonce GT HT valid schemaWidth
      secret outsideShake signedIndex enrollment.issuedLimbs (pre d) wallet log
    let e := (adv (Prod.fst <$> runPublic (provisionIssuer payload program) (fun _ => none))).toReal
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let ext := $ᵗ (↥keys → BindingDigest)
    let game := fun x =>
      let table := bbsOutsideBytes x
      let d := bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag))
      registeredEnrollmentGames (profile := profile) pg (verifier d) (parsed d) encodeNonce GT HT valid schemaWidth
        table secret outsideShake enrollment signedIndex (pre d) wallet log T U V sg
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    let loss := scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
      trialAllowance limbs cfg.reps (Fintype.card (PARoles profile)) ht hx T U
    e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((adv (ext >>= fun a => (game a).kept)).toReal + (adv (ext >>= fun a => (game a).forge)).toReal +
       (adv (ext >>= fun a => (game a).key)).toReal + (adv (ext >>= fun a => (game a).relation)).toReal +
       ((min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal) + e / (2^128 : Nat)) := by
  intro program e
  obtain ⟨ft,law⟩ := provisioned_enrolled_acceptance (profile := profile) pg payload fits issuer verifier parsed
    encodeNonce GT HT valid schemaWidth secret outsideShake enrollment signedIndex pre wallet log T U V sg
  refine ⟨ft, fun keys incl => ?_⟩
  let d := fun x : ↥keys → BindingDigest => bbsScalarView (toFieldWord (fixedExpand (bbsOutsideBytes x) payload issuerDomainTag))
  intro ext game cost loss
  have eq := (law keys incl).prEvent_eq (· = true)
  change adv (ext >>= fun x => (game x).accept) = adv (Prod.fst <$> runPublic (provisionIssuer payload program) (fun _ => none)) at eq
  dsimp only [e]
  rw [← eq]
  exact enrolled_quadratic_dependent_issuer (profile := profile) ext bbsOutsideBytes (fun x => issuer (d x)) pg
    (fun x => verifier (d x)) (fun x => parsed (d x)) encodeNonce fits GT HT valid schemaWidth secret
    outsideShake enrollment signedIndex (fun x => pre (d x)) wallet log qH qG shaBudget shakeBudget ht hx T U hb V sg
    (fun x _ => hsg (d x)) (fun x _ => domOK (d x)) (fun x _ => coreDecoded (d x))
    (fun x _ => positions (d x)) (fun x _ => framed (d x))

/-- The selected verifier quadratic bound with a fixed registered exterior
SHA reply and the actual domain provisioning before issuance. -/
theorem provisioned_read_quadratic_from_one (payload : ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuer : Nat → Issuer BLSScalar G1 L)
    (verifier : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuer d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verifier d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ d, (issuer d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (qH qG : Nat)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L)
    (hsg : ∀ a, ∀ n, (verifier a n).core.sg = sg)
    (domOK : ∀ a, ∀ n o, let v := verifier a n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = (issuer a).dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ a, ∀ n o, let v := verifier a n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ a, ∀ k n o, let v := verifier a n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = (issuer a).pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (framed : ∀ a, ∀ k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier a n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier a n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (seed : ByteArray) (digest : BindingDigest)
    (outsideBbs : readFirst bbsTag seed = none) (outsideDevice : readRole limbs cfg.reps seed = none) :
    let program := fun d => enrolledRawScore (profile := profile) pg (verifier d) (parsed d) encodeNonce GT HT valid schemaWidth
      secret outsideShake signedIndex enrollment.issuedLimbs (pre d) wallet log
    let e := (adv (Prod.fst <$> runPublic (provisionIssuer payload program) (Function.update (fun _ => none) seed (some digest)))).toReal
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let ext := $ᵗ (↥keys → BindingDigest)
    let game := fun x =>
      let table := Function.update (bbsOutsideBytes x) seed digest
      let d := bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag))
      registeredEnrollmentGames (profile := profile) pg (verifier d) (parsed d) encodeNonce GT HT valid schemaWidth
        table secret outsideShake enrollment signedIndex (pre d) wallet log T U V sg
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    let loss := scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
      trialAllowance limbs cfg.reps (Fintype.card (PARoles profile)) ht hx T U
    e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((adv (ext >>= fun a => (game a).kept)).toReal + (adv (ext >>= fun a => (game a).forge)).toReal +
       (adv (ext >>= fun a => (game a).key)).toReal + (adv (ext >>= fun a => (game a).relation)).toReal +
       ((min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal) + e / (2^128 : Nat)) := by
  intro program e
  obtain ⟨ft,law⟩ := provisioned_enrolled_acceptance_from_one (profile := profile) pg payload fits issuer verifier parsed
    encodeNonce GT HT valid schemaWidth secret outsideShake enrollment signedIndex pre wallet log T U V sg
    seed digest outsideBbs outsideDevice
  refine ⟨ft, fun keys incl => ?_⟩
  let outside := fun x : ↥keys → BindingDigest => Function.update (bbsOutsideBytes x) seed digest
  let d := fun x => bbsScalarView (toFieldWord (fixedExpand (outside x) payload issuerDomainTag))
  intro ext game cost loss
  have eq := (law keys incl).prEvent_eq (· = true)
  change adv (ext >>= fun x => (game x).accept) = adv (Prod.fst <$> runPublic (provisionIssuer payload program) (Function.update (fun _ => none) seed (some digest))) at eq
  dsimp only [e]
  rw [← eq]
  exact enrolled_quadratic_dependent_issuer (profile := profile) ext outside (fun x => issuer (d x)) pg
    (fun x => verifier (d x)) (fun x => parsed (d x)) encodeNonce fits GT HT valid schemaWidth secret
    outsideShake enrollment signedIndex (fun x => pre (d x)) wallet log qH qG shaBudget shakeBudget ht hx T U hb V sg
    (fun x _ => hsg (d x)) (fun x _ => domOK (d x)) (fun x _ => coreDecoded (d x))
    (fun x _ => positions (d x)) (fun x _ => framed (d x))

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
