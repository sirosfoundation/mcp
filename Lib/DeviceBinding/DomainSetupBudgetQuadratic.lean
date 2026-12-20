-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PublicEnrollmentQuadratic

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {S G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]

/-- Average the checked pointwise quadratic inequality when a single public
draw determines both the outside SHA function and the BBS issuer used for
issuance and verification. The kept event is retained explicitly. Charging
it to concrete public SHA collision and recovery games is a separate step. -/
theorem enrolled_quadratic_dependent_issuer
    (draw : ProbComp S) (outside : S → ByteArray → BindingDigest)
    (issuer : S → Issuer BLSScalar G1 L) (pg : PedGens G1)
    (verifier : ∀ a, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuer a) pg)
    (parsed : ∀ a n, ParsedBindingTail pg (verifier a n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuer a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (qH qG : Nat)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L)
    (hsg : ∀ a ∈ support draw, ∀ n, (verifier a n).core.sg = sg)
    (domOK : ∀ a ∈ support draw, ∀ n o, let v := verifier a n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = (issuer a).dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ a ∈ support draw, ∀ n o, let v := verifier a n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ a ∈ support draw, ∀ k n o, let v := verifier a n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = (issuer a).pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (framed : ∀ a ∈ support draw, ∀ k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier a n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier a n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size) :
    let game := fun a => registeredEnrollmentGames (profile := profile) pg (verifier a) (parsed a) encodeNonce
      GT HT valid schemaWidth (outside a) secret outsideShake enrollment signedIndex (pre a) wallet log T U V sg
    let e := (adv (draw >>= fun a => (game a).accept)).toReal
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    let loss := scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
      trialAllowance limbs cfg.reps (Fintype.card (PARoles profile)) ht hx T U
    e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((adv (draw >>= fun a => (game a).kept)).toReal + (adv (draw >>= fun a => (game a).forge)).toReal +
       (adv (draw >>= fun a => (game a).key)).toReal + (adv (draw >>= fun a => (game a).relation)).toReal +
       ((min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal) + e / (2^128 : Nat)) := by
  classical
  intro game e cost loss
  let cases := fun i : Fin 4 => fun a : S => ![(game a).kept,(game a).forge,(game a).key,(game a).relation] i
  have h := mix_rate_const_family draw (fun a => (game a).accept) cases (qG+1 : Nat) (2^128 : Nat)
    ((min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal) (by
      intro a ha
      have fixed := enrolled_registered_bound_of_preNonceIssuance (profile := profile) pg (verifier a) (parsed a)
        encodeNonce indexFits GT HT valid schemaWidth (outside a) secret outsideShake enrollment signedIndex
        (pre a) wallet log qH qG shaBudget shakeBudget ht hx T U hb V sg (hsg a ha) (domOK a ha)
        (coreDecoded a ha) (positions a ha) (framed a ha)
      simp only [adv] at fixed
      simp only [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨prEvent_ne_top _,prEvent_ne_top _⟩,prEvent_ne_top _⟩) (prEvent_ne_top _),
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _,prEvent_ne_top _⟩) (prEvent_ne_top _),
        ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)] at fixed
      simpa only [cases,game,cost,loss,registeredEnrollmentGames,routedEnrollmentGames,adv,Fin.sum_univ_succ,Matrix.cons_val_zero,
        Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,prEvent_map,decide_eq_true_eq,add_assoc]
        using fixed)
  simpa only [e,cases,adv,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,add_assoc] using h

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
