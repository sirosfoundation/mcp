-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryRegisteredReplay

/-! Every table entry used by a successful auxiliary search is the result
of the registered byte-query observer at that very table. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket CanonicalFourSlot

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem supported_observations (outside : ByteArray → BindingDigest) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (x : Sample) (parsed : ParsedBindingTail pg v)
    (wallet : OracleComp Client Out) (log : SigningLog) (F : Family limbs cfg.reps Obs Obs)
    (w : World limbs cfg.reps) :
    let pass := observePublicPass (profile := profile) pg v parsed wallet
    let choose := registeredChoice outsideShake x pass
    let org := (F w).1.1.1
    let child := (F w).1.2.1
    let table := sha outside w
    F ∈ support (signedOutputs outside secret (joinedShake outsideShake x.1) (physicalReportClient pass choose) log) →
      org = fixedObservation (profile := profile) pg v table (joinedShake outsideShake x.1) parsed org.output ∧
      child = fixedObservation (profile := profile) pg v table
        (joinedShake outsideShake (Function.update x.1 org.binding x.2)) parsed child.output := by
  intro pass choose org child table supported
  have law := support_eq_of_evalDistEq (physicalReport_law outside secret (joinedShake outsideShake x.1)
    pass choose log w)
  rw [support_map] at law
  have member := law ▸ Set.mem_image_of_mem (fun f : Family limbs cfg.reps Obs Obs => f w) supported
  change F w ∈ support ((simulateQ (Signing.signingImpl p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table) secret)
    (physicalPair table (joinedShake outsideShake x.1) pass (registeredChoice outsideShake x pass))).run log) at member
  have choiceEq : registeredChoice outsideShake x pass =
      fun z => (joinedShake outsideShake (Function.update x.1 z.1.binding x.2),pass) := by
    funext z
    rw [joinedShake_update]
    rfl
  rw [choiceEq] at member
  rw [observedPhysicalPair (profile := profile) pg v table outsideShake parsed wallet x] at member
  rw [simulateQ_map, StateT.run_map, support_map] at member
  obtain ⟨pair, _, result⟩ := member
  dsimp only [org, child]
  rw [← result]
  exact ⟨rfl,rfl⟩

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
