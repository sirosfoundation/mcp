-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ProvisionedIssuerExecution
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

/-- Evaluate the actual issuer and pre-nonce issuance on a fixed exterior
table with the fresh replay coordinates sampled. This law can be instantiated
with an issuer derived from that exterior's setup word. -/
theorem enrolled_acceptance_fixed_exterior
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) (T U V : Nat) (sg : SigGens G1 L) (outside : ByteArray → BindingDigest) :
    let program := enrolledRawScore (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      secret outsideShake signedIndex enrollment.issuedLimbs pre wallet log
    let draw := do
      let s ← $ᵗ SeedTable
      let w ← $ᵗ World limbs cfg.reps
      pure (w,s)
    (registeredEnrollmentGames (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      outside secret outsideShake enrollment signedIndex pre wallet log T U V sg).accept =ᵈ
      (draw >>= fun w => simulateQ (Signing.Table.fixed (sha (bbsOutside outside w.2) w.1)) program) := by
  intro program draw
  let W := World limbs cfg.reps
  let Z := I.K × ((State × List (Fin L → BLSScalar)) × Nonce)
  let Q := secret • p256Generator
  let keyed : ProbComp Z := do
    let k ← I.keyGen
    let z ← preNonceDraw I k Q signedIndex enrollment.issuedLimbs pre
    pure (k,z)
  let evaluate := fun (w : W × SeedTable) (z : Z) =>
    let table := sha (bbsOutside outside w.2) w.1
    let n := z.2.2
    let v := verifier n
    let score := registeredScore (profile := profile) pg v GT HT valid z.1 schemaWidth (encodeNonce n)
    (firstGood (fun _ => score)) <$> observedExperiment (profile := profile) pg v secret table outsideShake
      (wallet z.2.1.1 n Q) (parsed n) log
  let exec := fun (w : W × SeedTable) => simulateQ (Signing.Table.fixed (sha (bbsOutside outside w.2) w.1)) program
  have raw (w : W × SeedTable) : exec w =ᵈ keyed >>= evaluate w := by
    simp only [exec,program,enrolledRawScore,simulateQ_bind,Signing.simulateQ_fixed_liftCoins,keyed,bind_assoc,pure_bind]
    apply _root_.EvalDistEq.bind_right
    intro k
    apply _root_.EvalDistEq.bind_right
    intro a
    exact originalRawScore_fixed (profile := profile) pg (verifier a.2) _ secret outsideShake
      (parsed a.2) (wallet a.1.1 a.2 Q) log _
  have swap := OracleComp.EvalDistEq.bind_bind_swap keyed draw (fun z ws => evaluate ws z)
  refine EvalDistEq.trans ?_ (_root_.EvalDistEq.bind_right draw raw).symm
  simpa only [registeredEnrollmentGames,routedEnrollmentGames,keyed,Q,draw,evaluate,bind_assoc,pure_bind,bind_map_left,map_bind] using swap

/-- A scoped issuer is provisioned before issuance with the public hash of
the configured payload. Genuine issuance precedes the nonce and the verifier
uses the same domain-dependent family as the registered acceptance game. -/
theorem provisioned_enrolled_acceptance (payload : ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (verify : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verify d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) (T U V : Nat) (sg : SigGens G1 L) :
    let program := fun d => enrolledRawScore (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid schemaWidth
      secret outsideShake signedIndex enrollment.issuedLimbs (pre d) wallet log
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ (↥keys → BindingDigest)) >>= fun x =>
        let outside := bbsOutsideBytes x
        let d := bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))
        (registeredEnrollmentGames (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid schemaWidth
          outside secret outsideShake enrollment signedIndex (pre d) wallet log T U V sg).accept)
      =ᵈ Prod.fst <$> runPublic (provisionIssuer payload program) (fun _ => none) := by
  intro program
  obtain ⟨footprint, law⟩ := provisionIssuer_public_execution fits payload program
  refine ⟨footprint, fun keys incl => ?_⟩
  let E := ↥keys → BindingDigest
  let W := World limbs cfg.reps
  let perm : (E × SeedTable × W) ≃ BbsWorldDraw limbs cfg.reps keys :=
    ⟨fun z => ((z.2.2,z.2.1),z.1), fun z => (z.2,z.1.2,z.1.1), fun _ => rfl, fun _ => rfl⟩
  let run := fun (z : BbsWorldDraw limbs cfg.reps keys) =>
    let d := bbsScalarView (toFieldWord (fixedExpand (bbsOutsideBytes z.2) payload issuerDomainTag))
    simulateQ (Signing.Table.fixed (bbsPublicFunction z)) (program d)
  have shuffle := (SampleableType.map_uniformSample_evalDistEq_of_bijective perm.bijective).bind_left run
  refine EvalDistEq.trans ?_ (shuffle.trans (law keys incl))
  rw [bind_map_left,SampleableType.uniformSample_prod_eq_bind E (SeedTable × W),bind_assoc]
  apply _root_.EvalDistEq.bind_right
  intro x
  let d := bbsScalarView (toFieldWord (fixedExpand (bbsOutsideBytes x) payload issuerDomainTag))
  have slice := enrolled_acceptance_fixed_exterior (profile := profile) pg (verify d) (parsed d) encodeNonce
    GT HT valid schemaWidth secret outsideShake enrollment signedIndex (pre d) wallet log T U V sg (bbsOutsideBytes x)
  simp only [SampleableType.uniformSample_prod_eq_bind SeedTable W, perm, program, Equiv.coe_fn_mk,
    bind_assoc, pure_bind]
  simp only [bind_assoc, pure_bind] at slice
  convert slice using 1
  rfl


/-- The selected acceptance event and real pre-nonce issuance can retain
one exterior SHA reply from registration in every verifier replay. -/
theorem provisioned_enrolled_acceptance_from_one (payload : ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (verify : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verify d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) (T U V : Nat) (sg : SigGens G1 L)
    (seed : ByteArray) (digest : BindingDigest)
    (outsideBbs : readFirst bbsTag seed = none) (outsideDevice : readRole limbs cfg.reps seed = none) :
    let program := fun d => enrolledRawScore (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid schemaWidth
      secret outsideShake signedIndex enrollment.issuedLimbs (pre d) wallet log
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ (↥keys → BindingDigest)) >>= fun x =>
        let outside := Function.update (bbsOutsideBytes x) seed digest
        let d := bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))
        (registeredEnrollmentGames (profile := profile) pg (verify d) (parsed d) encodeNonce GT HT valid schemaWidth
          outside secret outsideShake enrollment signedIndex (pre d) wallet log T U V sg).accept)
      =ᵈ Prod.fst <$> runPublic (provisionIssuer payload program) (Function.update (fun _ => none) seed (some digest)) := by
  intro program
  obtain ⟨footprint, law⟩ := provisionIssuer_public_execution_from_one fits payload program seed digest outsideBbs outsideDevice
  refine ⟨footprint, fun keys incl => ?_⟩
  let E := ↥keys → BindingDigest
  let W := World limbs cfg.reps
  let perm : (E × SeedTable × W) ≃ BbsWorldDraw limbs cfg.reps keys :=
    ⟨fun z => ((z.2.2,z.2.1),z.1), fun z => (z.2,z.1.2,z.1.1), fun _ => rfl, fun _ => rfl⟩
  let run := fun (z : BbsWorldDraw limbs cfg.reps keys) =>
    let outside := Function.update (bbsOutsideBytes z.2) seed digest
    let d := bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))
    simulateQ (Signing.Table.fixed (sha (bbsOutside outside z.1.2) z.1.1)) (program d)
  have shuffle := (SampleableType.map_uniformSample_evalDistEq_of_bijective perm.bijective).bind_left run
  refine EvalDistEq.trans ?_ (shuffle.trans (law keys incl))
  rw [bind_map_left,SampleableType.uniformSample_prod_eq_bind E (SeedTable × W),bind_assoc]
  apply _root_.EvalDistEq.bind_right
  intro x
  let outside := Function.update (bbsOutsideBytes x) seed digest
  let d := bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))
  have slice := enrolled_acceptance_fixed_exterior (profile := profile) pg (verify d) (parsed d) encodeNonce
    GT HT valid schemaWidth secret outsideShake enrollment signedIndex (pre d) wallet log T U V sg outside
  simp only [SampleableType.uniformSample_prod_eq_bind SeedTable W, perm, program, Equiv.coe_fn_mk,
    bind_assoc, pure_bind]
  simp only [bind_assoc, pure_bind] at slice
  convert slice using 1


end DeviceBinding.SharedShaReplay.AuxiliaryCommon
