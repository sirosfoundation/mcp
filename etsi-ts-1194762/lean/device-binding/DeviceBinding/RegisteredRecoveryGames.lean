-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.KeptRecoveryAlternatives

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {G1 Tom Out Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- The ECDSA experiment uses the same base table and BBS seed, SHAKE sample, physical world,
and digest as the retained original. Only the two physical passes invoke the external device signer. -/
noncomputable def registeredStrongDraw (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (outside : ByteArray → BindingDigest)
    (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v)
    (wallet : P256Point → OracleComp Client Out) (secret : P256Scalar) (fallback : ByteArray) : ProbComp Bool := do
  let seed ← $ᵗ SeedTable
  let x ← $ᵗ Sample
  let w ← $ᵗ World limbs cfg.reps
  strongAtDraw (profile := profile) pg v GT HT valid k schemaWidth nonce (bbsOutside outside seed)
    outsideShake parsed wallet secret fallback x w

theorem bbsPhysical_le_strong (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (outside : ByteArray → BindingDigest)
    (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v)
    (wallet : P256Point → OracleComp Client Out) (secret : P256Scalar) (nonzero : secret ≠ 0)
    (fallback : ByteArray) (s T U V : Nat) (budget : IsQueryBoundP (wallet (secret • p256Generator))
      (fun t => physicalSignCost t = true) s) :
    let Q := secret • p256Generator
    let report := physicalCandidate (profile := profile) pg v GT HT valid k schemaWidth nonce Q
    let run := bbsSearch (profile := profile) pg v outside secret outsideShake parsed (wallet Q) [] T U V
    Pr{let r ← run}[observedOriginalWin secret (report (r.2.2.1.1 r.2.2.1.2))] ≤
      adv (registeredStrongDraw (profile := profile) pg v GT HT valid k schemaWidth nonce outside outsideShake
        parsed wallet secret fallback) + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  intro Q report run
  let reg := fun seed => registeredSearch (profile := profile) pg v (bbsOutside outside seed)
    secret outsideShake parsed (wallet Q) [] T U
  let event := fun r : SearchRecord (InnerDigestNative.Observation Out limbs cfg.reps) limbs cfg.reps T U =>
    observedOriginalWin secret (report (r.2.1.1 r.2.1.2))
  have project := (bbsSearch_record (profile := profile) pg v outside secret outsideShake parsed (wallet Q) [] T U V).map Prod.snd
  simp only [map_bind,map_pure,bind_pure,Functor.map_map] at project
  have median := project.prEvent_eq event
  rw [prEvent_map] at median
  exact median.le.trans (average_event_bound ($ᵗ SeedTable) reg
    (fun seed => ($ᵗ Sample) >>= fun x => ($ᵗ World limbs cfg.reps) >>=
      strongAtDraw (profile := profile) pg v GT HT valid k schemaWidth nonce (bbsOutside outside seed)
        outsideShake parsed wallet secret fallback x) event (· = true) _ fun seed =>
      sampled_physical_candidate_le_strong (profile := profile) pg v GT HT valid k schemaWidth nonce
        (bbsOutside outside seed) outsideShake parsed wallet secret nonzero fallback s T U budget)

private theorem relExp_output {F G X : Type} [Field F] [AddCommGroup G] [Module F G]
    (gens : List G) (draw : ProbComp X) (out : X → List F) :
    adv (relExp gens (out <$> draw)) = Pr{let x ← draw}[IsGenRel gens (out x)] := by
  classical
  unfold adv relExp
  rw [bind_map_left]
  exact Socket.prEvent_bind_pure_congr _ _ _ (fun _ => rfl)

variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

theorem kept_recovery_le_games [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (nonzero : secret ≠ 0)
    (outsideShake : ByteArray → Prefix128) (k : I.K) (n : Nonce) (wallet : P256Point → OracleComp Client Out)
    (fallback : ByteArray) (s T U V : Nat)
    (budget : IsQueryBoundP (wallet (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (framed : ∀ o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog,
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size) :
    let Q := secret • p256Generator
    let v := verifier n
    let run := bbsSearch (profile := profile) pg v outside secret outsideShake (parsed n) (wallet Q) [] T U V
    let coeffs := bbsRelationVectorsAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside secret k n
    Pr{let r ← run}[bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside k n r ∧
      bbsRecoveryAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside secret k n r] ≤
      (adv (registeredStrongDraw (profile := profile) pg v GT HT valid k schemaWidth (encodeNonce n) outside
        outsideShake (parsed n) wallet secret fallback) + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv (relExp [GT,HT] ((fun r => (coeffs r).1) <$> run)) +
       adv (relExp [pg.Y0,pg.Y1] ((fun r => (coeffs r).2) <$> run))) := by
  intro Q v run coeffs
  let report := physicalCandidate (profile := profile) pg v GT HT valid k schemaWidth (encodeNonce n) Q
  let win := fun r : BbsRecord Out limbs cfg.reps T U V => observedOriginalWin secret (report (r.2.2.1.1 r.2.2.1.2))
  let tom := fun r => IsGenRel [GT,HT] (coeffs r).1
  let bls := fun r => IsGenRel [pg.Y0,pg.Y1] (coeffs r).2
  rw [relExp_output,relExp_output]
  apply le_trans (b := Pr{let r ← run}[win r ∨ tom r ∨ bls r])
  · apply prEvent_mono_of_support
    intro r support both
    exact kept_recovery_alternatives (profile := profile) pg verifier parsed encodeNonce indexFits GT HT valid
      schemaWidth outside secret outsideShake k n (wallet Q) [] T U V r support both.1 both.2 framed
  · exact (prEvent_or_le run _ _).trans (add_le_add
      (bbsPhysical_le_strong (profile := profile) pg v GT HT valid k schemaWidth (encodeNonce n) outside
        outsideShake (parsed n) wallet secret nonzero fallback s T U V budget) (prEvent_or_le run _ _))

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
