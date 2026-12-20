-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.EnrolledRawScore

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer Rewinding
open CanonicalFourSlot Socket

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable [SampleableType Nonce]
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- The factorisation of the ideal SHA table used by the fork proof and the one-pass verifier
with a lazy SHA oracle have exactly the same acceptance distribution. -/
theorem routed_lazy_acceptance
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    {issuanceWidth : Nat} (signedIndex : Fin issuanceWidth → Fin L) (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) (T U V : Nat) (sg : SigGens G1 L) :
    let program := enrolledRawScore (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      secret outsideShake signedIndex issuedLimbs pre wallet log
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ (↥keys → BindingDigest)) >>= fun x =>
        (routedEnrollmentGames (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
          (bbsOutsideBytes x) secret outsideShake signedIndex issuedLimbs pre wallet log T U V sg).accept)
      =ᵈ Prod.fst <$> runPublic program (fun _ => none) := by
  intro program
  obtain ⟨footprint,bound⟩ := signedRaw_public_execution (limbs := limbs) (reps := cfg.reps) indexFits program
  refine ⟨footprint,fun keys incl => ?_⟩
  let E := ↥keys → BindingDigest
  let W := World limbs cfg.reps
  let Z := I.K × ((State × List (Fin L → BLSScalar)) × Nonce)
  let Q := secret • p256Generator
  let keyed : ProbComp Z := do
    let k ← I.keyGen
    let z ← preNonceDraw I k Q signedIndex issuedLimbs pre
    pure (k,z)
  let evaluate := fun (ext : E) (w : W × SeedTable) (z : Z) =>
    let table := sha (bbsOutside (bbsOutsideBytes ext) w.2) w.1
    let n := z.2.2
    let v := verifier n
    let score := registeredScore (profile := profile) pg v GT HT valid z.1 schemaWidth (encodeNonce n)
    (firstGood (fun _ => score)) <$> observedExperiment (profile := profile) pg v secret table outsideShake
      (wallet z.2.1.1 n Q) (parsed n) log
  let exec := fun (z : BbsWorldDraw limbs cfg.reps keys) => simulateQ (Signing.Table.fixed (bbsPublicFunction z)) program
  have raw (z : BbsWorldDraw limbs cfg.reps keys) : exec z =ᵈ keyed >>= evaluate z.2 z.1 := by
    simp only [exec,program,enrolledRawScore,simulateQ_bind,Signing.simulateQ_fixed_liftCoins,keyed,bind_assoc,pure_bind]
    apply _root_.EvalDistEq.bind_right
    intro k
    apply _root_.EvalDistEq.bind_right
    intro a
    exact originalRawScore_fixed (profile := profile) pg (verifier a.2) (bbsPublicFunction z) secret outsideShake
      (parsed a.2) (wallet a.1.1 a.2 Q) log _
  let perm : (E × SeedTable × W) ≃ BbsWorldDraw limbs cfg.reps keys :=
    ⟨fun z => ((z.2.2,z.2.1),z.1),fun z => (z.2,z.1.2,z.1.1),fun _ => rfl,fun _ => rfl⟩
  have shuffle := (SampleableType.map_uniformSample_evalDistEq_of_bijective perm.bijective).bind_left
    (fun z => keyed >>= evaluate z.2 z.1)
  have tail := (_root_.EvalDistEq.bind_right ($ᵗ (BbsWorldDraw limbs cfg.reps keys)) raw).symm.trans (bound keys incl)
  refine EvalDistEq.trans ?_ (shuffle.trans tail)
  rw [bind_map_left,SampleableType.uniformSample_prod_eq_bind E (SeedTable × W),bind_assoc]
  apply _root_.EvalDistEq.bind_right
  intro ext
  let draw : ProbComp (W × SeedTable) := do
    let seed ← $ᵗ SeedTable
    let w ← $ᵗ W
    pure (w,seed)
  have swap := OracleComp.EvalDistEq.bind_bind_swap keyed draw (fun z ws => evaluate ext ws z)
  simpa only [routedEnrollmentGames,keyed,Q,draw,evaluate,perm,SampleableType.uniformSample_prod_eq_bind SeedTable W,
    Equiv.coe_fn_mk,bind_assoc,pure_bind,bind_map_left,map_bind] using swap

/-- Specialize the lazy SHA transport to the registered device issuance filter. -/
theorem enrolled_lazy_acceptance
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) (T U V : Nat) (sg : SigGens G1 L) :
    let program := enrolledRawScore (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      secret outsideShake signedIndex enrollment.issuedLimbs pre wallet log
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ (↥keys → BindingDigest)) >>= fun x =>
        (registeredEnrollmentGames (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
          (bbsOutsideBytes x) secret outsideShake enrollment signedIndex pre wallet log T U V sg).accept)
      =ᵈ Prod.fst <$> runPublic program (fun _ => none) :=
  routed_lazy_acceptance (profile := profile) pg verifier parsed encodeNonce indexFits GT HT valid schemaWidth
    secret outsideShake signedIndex enrollment.issuedLimbs pre wallet log T U V sg

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
