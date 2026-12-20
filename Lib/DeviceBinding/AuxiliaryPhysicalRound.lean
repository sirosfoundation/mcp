-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryRegisteredAnchor

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket CanonicalFourSlot ShakeProjection

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

def observationWords (profile : Profile) {limbs reps bits : Nat} (fits : bits ≤ 384)
    (o : InnerDigestNative.Observation Out limbs reps) : ChallengeWords profile limbs reps bits :=
  (projectDeviceTuple profile limbs reps bits fits (o.binding,o.words)).2

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem registered_physical_round (fits : cfg.bc ≤ 384)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (x : Sample) (parsed : ParsedBindingTail pg v) (wallet : OracleComp Client Out) (log : SigningLog)
    (F : Family limbs cfg.reps Obs Obs)
    (supported : supportedFamily (profile := profile) pg v outside secret outsideShake x parsed wallet log F)
    (score : DigestWords → Obs × SigningLog → Bool) (w : World limbs cfg.reps)
    (passed : changedGood (fun a : Obs × SigningLog => a.1.binding) score (x,(F w).1) = true) :
    let a := (F w).1.1.1
    let b := (F w).1.2.1
    let table := sha outside w
    (∃ i : SMRound, (observationWords profile fits a).smBit i ≠ (observationWords profile fits b).smBit i) ∧
      ((v.device.statement a.output = v.device.statement b.output ∧ v.device.first a.output = v.device.first b.output) ∨
        collideAt table (innerMessage pg v a.output) (innerMessage pg v b.output) ∨
        collideAt table (outerInput pg v table parsed a.output) (outerInput pg v table parsed b.output)) := by
  intro a b table
  simp only [changedGood,Bool.and_eq_true,decide_eq_true_eq] at passed
  obtain ⟨⟨⟨_,different⟩,_⟩,same⟩ := passed
  change x.2 ≠ x.1 a.binding at different
  change b.binding = a.binding at same
  obtain ⟨org,child⟩ := supported_observations (profile := profile) pg v outside secret outsideShake x parsed wallet log F w supported
  have observedBits (o : Obs) (words : DigestWords)
      (fixed : o = fixedObservation (profile := profile) pg v table (joinedShake outsideShake words) parsed o.output) :
      (observationWords profile fits o).smBit = bitsEquiv (words o.binding) := by
    conv_lhs => rw [fixed]
    let d := selectedRoot pg v table parsed o.output
    change (projectDeviceTuple profile limbs cfg.reps cfg.bc fits
      (d,fixedVerifierWords table (joinedShake outsideShake words) profile limbs cfg.reps d)).2.smBit = _
    rw [projectVerifier_smBit]
    have rootEq : o.binding = d := congrArg InnerDigestNative.Observation.binding fixed
    simp only [joinedShake,readAddress_address,rootEq]
  have ba := observedBits a x.1 org
  have bb := observedBits b (Function.update x.1 a.binding x.2) child
  rw [same,Function.update_self] at bb
  constructor
  · by_contra! h
    exact different (bitsEquiv.injective (bb.symm.trans ((funext h).symm.trans ba)))
  · apply sameRoot_anchor_or_collision pg v table parsed a.output b.output
    exact (congrArg InnerDigestNative.Observation.binding org).symm.trans
      (same.symm.trans (congrArg InnerDigestNative.Observation.binding child))

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
