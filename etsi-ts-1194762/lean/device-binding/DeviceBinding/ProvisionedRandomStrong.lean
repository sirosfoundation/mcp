-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RandomEnrollmentStrong
import DeviceBinding.ProvisionedEnrollmentRecovery

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce] [DecidableEq G1] [DecidableEq Tom]

/-- At each sampled exterior, provision the issuer from that exterior before
calling the ordinary strong-forgery challenger. The simulated wallet receives
only the device public key and has the previously checked two-pass signing budget. -/
theorem provisioned_strong_game_eq
    (payload : ByteArray) (keys : Finset ByteArray) (issuers : Nat → Issuer BLSScalar G1 L) (pg : PedGens G1)
    (verify : ∀ a, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers a) pg)
    (parsed : ∀ a n, ParsedBindingTail pg (verify a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (outsideShake : ByteArray → Prefix128)
    (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (T U V : Nat)
    (outside : (↥keys → BindingDigest) → ByteArray → BindingDigest := bbsOutsideBytes) :
    let draw := Signing.sampleSigningKey P256Scalar
    let ext := $ᵗ (↥keys → BindingDigest)
    let dom := fun x => bbsScalarView (toFieldWord (fixedExpand (outside x) payload issuerDomainTag))
    (draw >>= fun d => ext >>= fun x =>
      (enrolledRecoveryGamesAtExterior (profile := profile) pg (verify (dom x)) (parsed (dom x)) encodeNonce GT HT
        valid schemaWidth (outside x) d.val outsideShake signedIndex
        (signingKeyEnrollment cfg.bx width d).issuedLimbs (pre (dom x)) wallet fallback T U V).strong) =ᵈ
      (do let x ← ext
          let (seed, sh, w) ← sampleStrongWorld limbs cfg.reps
          let table := sha (bbsOutside (outside x) seed) w
          Signing.strongForgeExperiment p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table)
            (selectedEnrollmentStrongAdversary (profile := profile) pg (verify (dom x)) (parsed (dom x)) encodeNonce
              GT HT valid schemaWidth width signedIndex (pre (dom x)) wallet fallback table outsideShake sh)) := by
  intro draw ext dom
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply _root_.EvalDistEq.bind_right
  intro x
  let I := issuers (dom x)
  let coins := sampleStrongWorld limbs cfg.reps
  let setup := fun (d : EnrollmentSecret) (k : I.K) =>
    preNonceDraw I k (d.val • p256Generator) signedIndex (signingKeyEnrollment cfg.bx width d).issuedLimbs (pre (dom x)) (Nonce := Nonce)
  let trial := fun (d : EnrollmentSecret) (k : I.K)
      (z : (State × List (Fin L → BLSScalar)) × Nonce) (world : SeedTable × Sample × World limbs cfg.reps) =>
    strongAtDraw (profile := profile) pg (verify (dom x) z.2) GT HT valid k schemaWidth
      (encodeNonce z.2) (bbsOutside (outside x) world.1) outsideShake (parsed (dom x) z.2)
      (wallet z.1.1 z.2) d.val fallback world.2.1 world.2.2
  have original (d : EnrollmentSecret) :
      (enrolledRecoveryGamesAtExterior (profile := profile) pg (verify (dom x)) (parsed (dom x)) encodeNonce GT HT
        valid schemaWidth (outside x) d.val outsideShake signedIndex
        (signingKeyEnrollment cfg.bx width d).issuedLimbs (pre (dom x)) wallet fallback T U V).strong =
      (I.keyGen >>= fun k => setup d k >>= fun z => coins >>= trial d k z) := by
    simp only [enrolledRecoveryGamesAtExterior,registeredStrongDraw,coins,sampleStrongWorld,bind_assoc,pure_bind,setup,trial,I]
  simp_rw [original]
  have rearrange : (draw >>= fun d => I.keyGen >>= fun k => setup d k >>= fun z => coins >>= trial d k z) =ᵈ
      (draw >>= fun d => coins >>= fun w => I.keyGen >>= fun k => setup d k >>= fun z => trial d k z w) := by
    apply _root_.EvalDistEq.bind_right
    intro d
    refine (_root_.EvalDistEq.bind_right _ fun k => OracleComp.EvalDistEq.bind_bind_swap (setup d k) coins _).trans ?_
    exact OracleComp.EvalDistEq.bind_bind_swap I.keyGen coins _
  refine rearrange.trans ((OracleComp.EvalDistEq.bind_bind_swap draw coins _).trans ?_)
  apply _root_.EvalDistEq.bind_right
  rintro ⟨seed, sh, w⟩
  simp only [Signing.strongForgeExperiment_eq]
  apply _root_.EvalDistEq.bind_right
  intro d
  rw [selectedEnrollmentStrongTrial_eq]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
