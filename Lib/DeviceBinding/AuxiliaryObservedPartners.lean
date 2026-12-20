-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryScoredDevice

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting Rewinding Socket CanonicalFourSlot AuxiliaryTrials AuxiliaryXmd

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem observed_original_words (fits : cfg.bc ≤ 256)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (x : Sample) (parsed : ParsedBindingTail pg v) (wallet : OracleComp Client Out) (log : SigningLog)
    (F : Family limbs cfg.reps Obs Obs)
    (supported : supportedFamily (profile := profile) pg v outside secret outsideShake x parsed wallet log F)
    (w : World limbs cfg.reps) :
    let obs := (F w).1.1.1
    observationWords profile (fits.trans (by decide)) obs =
      projectedWords (limbs := limbs) (reps := cfg.reps) profile cfg.bc fits (sha outside w)
        (joinedShake outsideShake x.1) obs.binding := by
  intro obs
  have fixed := (supported_observations (profile := profile) pg v outside secret outsideShake x parsed wallet log F w supported).1
  change obs = fixedObservation (profile := profile) pg v _ _ _ obs.output at fixed
  conv_lhs => rw [fixed]
  conv_rhs => rw [show obs.binding = _ from congrArg InnerDigestNative.Observation.binding fixed]
  rfl

def transferWorld {n m : Nat} (w : World n m) (d : BindingDigest) (j : Fin n) (word : TransferBlock m) : World n m :=
  (Function.update w.1 (d,j) word,w.2)

def fieldWorld {n m : Nat} (outside : ByteArray → BindingDigest) (w : World n m) (d : BindingDigest)
    (r : Option SMRound) (word : BindingDigest) : World n m :=
  let seed := roleRemainder outside w r (b0Key (roleInput r d) (roleDST r))
  fillRole w r (Function.update (roleTable w r) seed word)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Read successful finite searches in the original verifier's own challenge
words. Every transfer limb receives its own returned word and every requested
field role receives a returned word. They all refer to the same original run. -/
theorem registered_returned_words {R : Type} (rounds : R → SMRound) (indexFits : limbs*cfg.reps ≤ 65536)
    (fits : cfg.bc ≤ 256) (outside : ByteArray → BindingDigest) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (x : Sample) (parsed : ParsedBindingTail pg v)
    (wallet : OracleComp Client Out) (log : SigningLog) (F : Family limbs cfg.reps Obs Obs)
    (supported : supportedFamily (profile := profile) pg v outside secret outsideShake x parsed wallet log F)
    (score : PhysicalReport Obs Obs → Bool) (w : World limbs cfg.reps) {T U : Nat} (draws : SearchCoins cfg.reps T U)
    (found : ¬searchMiss fits outside rounds F score (fun p => p.1.1.1.binding) w draws) :
    let d := (F w).1.1.1.binding
    let words := fun t => observationWords profile (fits.trans (by decide)) (F t).1.1.1
    (∀ j, ∃ word, firstPassing (transferTest fits F score (fun p => p.1.1.1.binding) w j) draws.1 = some word ∧
      ∃ i, (words w).transfer j i ≠ (words (transferWorld w d j word)).transfer j i) ∧
    (∀ r : Option R, ∃ word, firstPassing (roleTest outside F score (fun p => p.1.1.1.binding) w (r.map rounds)) draws.2 = some word ∧
      let role := r.map rounds
      let t := fieldWorld outside w d role word
      match role with
      | none => fieldChallenge (words w).link ≠ fieldChallenge (words t).link
      | some i => profile = .separatePA → paChallenge (words w) i ≠ paChallenge (words t) i) := by
  intro d words
  let root := fun p : PhysicalReport Obs Obs => p.1.1.1.binding
  have read := observed_original_words (profile := profile) pg v fits outside secret outsideShake x parsed wallet log F supported
  constructor
  · intro j
    cases outcome : firstPassing (transferTest fits F score root w j) draws.1 with
    | none => exact (found (Or.inl ⟨j,outcome⟩)).elim
    | some word =>
      refine ⟨word,rfl,?_⟩
      have diff := (transfer_partner_witness profile fits indexFits outside (joinedShake outsideShake x.1)
        F score root w j draws.1 word outcome).2.2
      simpa only [words,read,transferWorld,d,root] using diff
  · intro r
    have testEq : fieldTest outside rounds F score root w r = roleTest outside F score root w (r.map rounds) := by
      cases r <;> rfl
    cases outcome : firstPassing (roleTest outside F score root w (r.map rounds)) draws.2 with
    | none => exact (found (Or.inr ⟨r,testEq ▸ outcome⟩)).elim
    | some word =>
      refine ⟨word,rfl,?_⟩
      have diff := (role_partner_witness indexFits outside F score root w (r.map rounds) draws.2 word outcome).2.2
      cases r with
      | none =>
        dsimp only [Option.map_none]
        simp only [words,read,projected_link]
        exact Ne.symm diff
      | some i =>
        dsimp only [Option.map_some]
        intro h
        subst profile
        simp only [words,read,projected_pa]
        exact Ne.symm diff

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
