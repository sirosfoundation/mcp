-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.EnrolledPublicKeptBound

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- Actual acceptance, the kept event, and the three BBS-side games in the enrolled quadratic theorem. -/
structure EnrollmentGames where
  accept : ProbComp Bool
  kept : ProbComp Bool
  forge : ProbComp Bool
  key : ProbComp Bool
  relation : ProbComp Bool

noncomputable def routedEnrollmentGames
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    {issuanceWidth : Nat} (signedIndex : Fin issuanceWidth → Fin L) (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) (T U V : Nat) (sg : SigGens G1 L) : EnrollmentGames := by
  classical

  let Q := secret • p256Generator
  let keyed : ProbComp (I.K × ((State × List (Fin L → BLSScalar)) × Nonce)) := do
    let k ← I.keyGen
    let z ← preNonceDraw I k Q signedIndex issuedLimbs pre (Nonce := Nonce)
    pure (k, z)
  let draw : ProbComp (World limbs cfg.reps × SeedTable) := do
    let s ← $ᵗ SeedTable
    let w ← $ᵗ World limbs cfg.reps
    pure (w, s)
  let accept : ProbComp Bool := keyed >>= fun kz =>
    (fun c => firstGood (fun _ => registeredScore (profile := profile) pg (verifier kz.2.2) GT HT valid kz.1
      schemaWidth (encodeNonce kz.2.2)) c) <$>
    (draw >>= fun ws => observedExperiment (profile := profile) pg (verifier kz.2.2) secret
      (sha (bbsOutside outside ws.2) ws.1) outsideShake (wallet kz.2.1.1 kz.2.2 Q) (parsed kz.2.2) log)
  let cont := bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed outside secret
    outsideShake wallet log
  let run := issuanceRun Q signedIndex issuedLimbs pre cont
  let kept := fun t : I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × BbsRecord Out limbs cfg.reps T U V =>
    bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside t.1 t.2.1.2 t.2.2 ∧
    bbsMainAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth outside secret
      t.1 t.2.1.2 t.2.2
  let forger := preNonceAdversary Q signedIndex issuedLimbs pre cont
    (forgeOutput (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside)
  let keyer := preNonceAdversary Q signedIndex issuedLimbs pre cont
    (keyOutput (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside)
  let relater := preNonceRelation Q signedIndex issuedLimbs pre cont
    (relOutput (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside)
  exact ⟨accept, (fun t => decide (kept t)) <$> run, forgeExp I sg forger, keyExp I keyer, relExp (allGens sg pg) relater⟩

/-- The legacy single-enrollment game uses its registered limb values as the issuer filter. -/
noncomputable abbrev registeredEnrollmentGames
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) (T U V : Nat) (sg : SigGens G1 L) : EnrollmentGames :=
  routedEnrollmentGames (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth outside
    secret outsideShake signedIndex enrollment.issuedLimbs pre wallet log T U V sg

/-- Average a quadratic bound with the kept event and all three BBS games. -/
theorem EnrollmentGames.average_four_rates {S : Type} (draw : ProbComp S) (g : S → EnrollmentGames) (Q N c : ℝ)
    (bound : ∀ s ∈ support draw, (adv (g s).accept).toReal ^ 2 ≤ Q *
      ((adv (g s).kept).toReal + (adv (g s).forge).toReal + (adv (g s).key).toReal +
        (adv (g s).relation).toReal + c + (adv (g s).accept).toReal / N)) :
    (adv (draw >>= fun s => (g s).accept)).toReal ^ 2 ≤ Q *
      ((adv (draw >>= fun s => (g s).kept)).toReal + (adv (draw >>= fun s => (g s).forge)).toReal +
        (adv (draw >>= fun s => (g s).key)).toReal + (adv (draw >>= fun s => (g s).relation)).toReal +
        c + (adv (draw >>= fun s => (g s).accept)).toReal / N) := by
  let cases := fun i : Fin 4 => fun s : S => ![(g s).kept,(g s).forge,(g s).key,(g s).relation] i
  have h := mix_rate_const_family draw (fun s => (g s).accept) cases Q N c (by
    simpa [cases,adv,Fin.sum_univ_succ,add_assoc] using bound)
  simpa [cases,adv,Fin.sum_univ_succ,add_assoc] using h

theorem enrolled_public_quadratic
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (keys : Finset ByteArray) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (qH qG : Nat)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ n, (verifier n).core.sg = sg)
    (domOK : ∀ n o, let v := verifier n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ n o, let v := verifier n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ k n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (framed : ∀ k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size) :
    let ext := $ᵗ (↥keys → BindingDigest)
    let game := fun x => registeredEnrollmentGames (profile := profile) pg verifier parsed encodeNonce GT HT valid
      schemaWidth (bbsOutsideBytes x) secret outsideShake enrollment signedIndex pre wallet log T U V sg
    let e := (adv (ext >>= fun x => (game x).accept)).toReal
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    let loss := scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
      trialAllowance limbs cfg.reps (Fintype.card (PARoles profile)) ht hx T U
    e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((adv (ext >>= fun x => (game x).kept)).toReal + (adv (ext >>= fun x => (game x).forge)).toReal +
       (adv (ext >>= fun x => (game x).key)).toReal + (adv (ext >>= fun x => (game x).relation)).toReal +
       ((min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal) + e / (2^128 : Nat)) := by
  classical
  intro ext game e cost loss
  apply EnrollmentGames.average_four_rates ext game
  intro x _
  have fixed := enrolled_registered_bound_of_preNonceIssuance (profile := profile) pg verifier parsed encodeNonce
    indexFits GT HT valid schemaWidth (bbsOutsideBytes x) secret outsideShake enrollment signedIndex pre wallet log
    qH qG shaBudget shakeBudget ht hx T U hb V sg hsg domOK coreDecoded positions framed
  simp only [adv] at fixed
  simp only [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _,prEvent_ne_top _⟩,prEvent_ne_top _⟩) (prEvent_ne_top _),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _,prEvent_ne_top _⟩) (prEvent_ne_top _),
    ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)] at fixed
  simpa only [cost,loss,game,registeredEnrollmentGames,routedEnrollmentGames,adv,prEvent_map,decide_eq_true_eq,add_assoc] using fixed

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
