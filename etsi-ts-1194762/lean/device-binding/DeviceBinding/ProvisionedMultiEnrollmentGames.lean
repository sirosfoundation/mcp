-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MultiEnrollmentReadVerifier
import DeviceBinding.ProvisionedEnrollmentGames
import DeviceBinding.PublicEnrollmentQuadratic

/-! # Public-table execution for provisioned multi-enrollment

A public SHA expansion chooses the issuer before actual issuance. The sampled
exterior, internal challenge cells, issuer key, typed issuance and nonce are
then coupled to the genuine original verifier on one table.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer Rewinding
open CanonicalFourSlot Socket MultiEnrollmentPreNonce

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- An already registered exterior answer can be retained during public SHA
provisioning. Its address is outside the replay coordinates of both proofs. -/
structure ProvisionedEnrollmentSeed (limbs reps : Nat) where
  address : ByteArray
  digest : BindingDigest
  outsideBbs : readFirst bbsTag address = none
  outsideDevice : readRole limbs reps address = none

namespace ProvisionedEnrollmentSeed

variable {limbs reps : Nat}

def cache : Option (ProvisionedEnrollmentSeed limbs reps) → Cache
  | none => fun _ => none
  | some seed => Function.update (fun _ => none) seed.address (some seed.digest)

def exterior (seed : Option (ProvisionedEnrollmentSeed limbs reps))
    (table : ByteArray → BindingDigest) : ByteArray → BindingDigest :=
  match seed with
  | none => table
  | some value => Function.update table value.address value.digest

end ProvisionedEnrollmentSeed

variable {Id G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (registry : PresentationEnrollmentRegistry Id L cfg.bx limbs) (pg : PedGens G1)

/-- The standard issuer caller preserves the actual multi-enrollment gate and
its full signed vectors when run inside an ordinary issuer game. -/
def multiEnrollmentCaller (I : Issuer BLSScalar G1 L)
    (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK) :
    I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State :=
  fun pk _ => Prod.fst <$> route registry (I.dom pk) (pre pk registry.publicKey) []

/-- The BBS alternatives are the ordinary games against the issuer selected
by the public expansion. Their caller forwards all genuine admitted vectors. -/
noncomputable def provisionedMultiEnrollmentGames (payload : ByteArray)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (v : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (v d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128)
    (pre : ∀ d, Pre (Id := Id) (G1 := G1) (L := L) (State := State) (issuers d).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) (T U V : Nat)
    (sg : SigGens G1 L) (outside : ByteArray → BindingDigest) : EnrollmentGames :=
  let d := bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))
  routedEnrollmentGames (profile := profile) pg (v d) (parsed d) encodeNonce GT HT valid schemaWidth
    outside secret outsideShake (Fin.elim0 : Fin 0 → Fin L) []
    (multiEnrollmentCaller registry (issuers d) (pre d)) wallet log T U V sg

section Fixed

variable {I : Issuer BLSScalar G1 L}

/-- Fixing the exterior allows the normal challenge cells to be sampled before
the issuer and caller. The routed issuer logs every successful credential. -/
theorem multiEnrollment_acceptance_fixed_exterior
    (v : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (v n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128)
    (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (T U V : Nat) (sg : SigGens G1 L) (outside : ByteArray → BindingDigest) :
    let draw : ProbComp (World limbs cfg.reps × SeedTable) := do
      let s ← $ᵗ SeedTable
      let w ← $ᵗ World limbs cfg.reps
      pure (w,s)
    (routedEnrollmentGames (profile := profile) pg v parsed encodeNonce GT HT valid schemaWidth
      outside secret outsideShake (Fin.elim0 : Fin 0 → Fin L) []
      (multiEnrollmentCaller registry I pre) wallet log T U V sg).accept =ᵈ
      (draw >>= fun w => simulateQ (Signing.Table.fixed (sha (bbsOutside outside w.2) w.1))
        (multiEnrolledRawScore (profile := profile) registry pg v parsed encodeNonce GT HT valid schemaWidth
          secret outsideShake pre wallet log)) := by
  intro draw
  let W := World limbs cfg.reps
  let Z := I.K × ((State × List (Fin L → BLSScalar)) × Nonce)
  let Q := secret • p256Generator
  let keyed : ProbComp Z := do
    let k ← I.keyGen
    let z ← CanonicalFourSlot.preNonceDraw I k Q (Fin.elim0 : Fin 0 → Fin L) [] (multiEnrollmentCaller registry I pre)
    pure (k,z)
  let evaluate := fun (w : W × SeedTable) (z : Z) =>
    let table := sha (bbsOutside outside w.2) w.1
    let n := z.2.2
    let score := registeredScore (profile := profile) pg (v n) GT HT valid z.1 schemaWidth (encodeNonce n)
    firstGood (fun _ => score) <$> observedExperiment (profile := profile) pg (v n) secret table outsideShake
      (wallet z.2.1.1 n Q) (parsed n) log
  let exec := fun (w : W × SeedTable) => simulateQ (Signing.Table.fixed (sha (bbsOutside outside w.2) w.1))
    (multiEnrolledRawScore (profile := profile) registry pg v parsed encodeNonce GT HT valid schemaWidth
      secret outsideShake pre wallet log)
  have raw (w : W × SeedTable) : exec w =ᵈ keyed >>= evaluate w := by
    simp only [exec, multiEnrolledRawScore, withMultiEnrollment_eq_standard registry I pre Q,
      simulateQ_bind, Signing.simulateQ_fixed_liftCoins, keyed, bind_assoc, pure_bind]
    apply _root_.EvalDistEq.bind_right
    intro k
    apply _root_.EvalDistEq.bind_right
    intro z
    exact originalRawScore_fixed (profile := profile) pg (v z.2) _ secret outsideShake (parsed z.2)
      (wallet z.1.1 z.2 Q) log _
  have swap := OracleComp.EvalDistEq.bind_bind_swap keyed draw (fun z ws => evaluate ws z)
  refine EvalDistEq.trans ?_ (_root_.EvalDistEq.bind_right draw raw).symm
  simpa only [routedEnrollmentGames, keyed, Q, draw, evaluate, bind_assoc, pure_bind, bind_map_left, map_bind] using swap

end Fixed

/-- The scored original run has exactly the public-table distribution after
issuer provisioning and genuine typed issuance. A cached registration reply
may be fixed in the exterior table for every challenge replay. -/
theorem provisioned_multiEnrollment_acceptance (payload : ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (v : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (v d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128)
    (pre : ∀ d, Pre (Id := Id) (G1 := G1) (L := L) (State := State) (issuers d).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (T U V : Nat) (sg : SigGens G1 L) (seed : Option (ProvisionedEnrollmentSeed limbs cfg.reps)) :
    let program := fun d => multiEnrolledRawScore (profile := profile) registry pg (v d) (parsed d) encodeNonce
      GT HT valid schemaWidth secret outsideShake (pre d) wallet log
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ (↥keys → BindingDigest)) >>= fun x =>
        (provisionedMultiEnrollmentGames (profile := profile) registry pg payload issuers v parsed encodeNonce
          GT HT valid schemaWidth secret outsideShake pre wallet log T U V sg
          (ProvisionedEnrollmentSeed.exterior seed (bbsOutsideBytes x))).accept)
      =ᵈ Prod.fst <$> runPublic (provisionIssuer payload program) (ProvisionedEnrollmentSeed.cache seed) := by
  intro program
  let run {keys : Finset ByteArray} := fun (z : BbsWorldDraw limbs cfg.reps keys) =>
    let outside := ProvisionedEnrollmentSeed.exterior seed (bbsOutsideBytes z.2)
    let d := bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))
    simulateQ (Signing.Table.fixed (sha (bbsOutside outside z.1.2) z.1.1)) (program d)
  have provisioned : ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ BbsWorldDraw limbs cfg.reps keys) >>= run (keys := keys)) =ᵈ
        Prod.fst <$> runPublic (provisionIssuer payload program) (ProvisionedEnrollmentSeed.cache seed) := by
    cases seed with
    | none =>
      exact provisionIssuer_public_execution fits payload program
    | some seed =>
      simpa only [run, ProvisionedEnrollmentSeed.exterior, ProvisionedEnrollmentSeed.cache] using
        provisionIssuer_public_execution_from_one fits payload program seed.address seed.digest seed.outsideBbs seed.outsideDevice
  obtain ⟨footprint, law⟩ := provisioned
  refine ⟨footprint, fun keys incl => ?_⟩
  let E := ↥keys → BindingDigest
  let W := World limbs cfg.reps
  let perm : (E × SeedTable × W) ≃ BbsWorldDraw limbs cfg.reps keys :=
    ⟨fun z => ((z.2.2,z.2.1),z.1), fun z => (z.2,z.1.2,z.1.1), fun _ => rfl, fun _ => rfl⟩
  have shuffle := (SampleableType.map_uniformSample_evalDistEq_of_bijective perm.bijective).bind_left (run (keys := keys))
  refine EvalDistEq.trans ?_ (shuffle.trans (law keys incl))
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind E (SeedTable × W), bind_assoc]
  apply _root_.EvalDistEq.bind_right
  intro x
  let outside := ProvisionedEnrollmentSeed.exterior seed (bbsOutsideBytes x)
  let d := bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))
  have slice := multiEnrollment_acceptance_fixed_exterior (profile := profile) registry pg (v d) (parsed d) encodeNonce
    GT HT valid schemaWidth secret outsideShake (pre d) wallet log T U V sg outside
  simp only [SampleableType.uniformSample_prod_eq_bind SeedTable W, perm, program, Equiv.coe_fn_mk, bind_assoc, pure_bind]
  simp only [bind_assoc, pure_bind] at slice
  convert slice using 1
  rfl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
