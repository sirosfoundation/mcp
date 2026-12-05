-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryObservedPartners
import DeviceBinding.AuxiliaryRegisteredCoverage

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting Rewinding Socket CanonicalFourSlot AuxiliaryTrials

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem registered_family_support (outside : ByteArray → BindingDigest) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v)
    (wallet : OracleComp Client Out) (log : SigningLog) {T U : Nat} (z : SearchRecord Obs limbs cfg.reps T U)
    (sampled : z ∈ support (registeredSearch (profile := profile) pg v outside secret outsideShake parsed wallet log T U)) :
    supportedFamily (profile := profile) pg v outside secret outsideShake z.1 parsed wallet log z.2.1.1 := by
  unfold registeredSearch at sampled
  obtain ⟨x, _, rest⟩ := (mem_support_bind_iff _ _ _).mp sampled
  obtain ⟨result, selected, h⟩ := (mem_support_bind_iff _ _ _).mp rest
  rw [mem_support_pure_iff] at h
  subst z
  unfold searchExperiment at selected
  obtain ⟨source, sourceMem, draw⟩ := (mem_support_bind_iff _ _ _).mp selected
  rw [support_map] at draw
  obtain ⟨coins, _, rfl⟩ := draw
  unfold enriched at sourceMem
  obtain ⟨family, familyMem, world⟩ := (mem_support_bind_iff _ _ _).mp sourceMem
  rw [support_map] at world
  obtain ⟨w, _, rfl⟩ := world
  exact familyMem

def commonDeviceChecks (outside : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid) (o : Obs) : Prop :=
  nativeDeviceChecks p256_order_annihilates (InnerDigestSigning.p256Representative ∘ outside) pg GT HT
    (v.codec.nativeStatement (v.device.statement o.output) cfg.bx)
    (deviceBody pg v o.output,(o.binding,observationWords profile (valid.challengeMax.trans (by decide)) o))

/-- Starting with the very record drawn by the registered finite-search
experiment, the original, its physical bit replay, and every returned
auxiliary partner pass the device equations with one hash on signed messages.
The framing condition applies only to scored verifier outputs. -/
theorem registered_schedule_device_checks {R : Type} (rounds : R → SMRound) (indexFits : limbs*cfg.reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (parsed : ParsedBindingTail pg v) (wallet : OracleComp Client Out) (log : SigningLog)
    (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    {T U : Nat} (z : SearchRecord Obs limbs cfg.reps T U)
    (sampled : z ∈ support (registeredSearch (profile := profile) pg v outside secret outsideShake parsed wallet log T U)) :
    let F := z.2.1.1
    let w := z.2.1.2
    let draws := z.2.2
    let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
    let root := fun p : PhysicalReport Obs Obs => p.1.1.1.binding
    let d := root (F w)
    let validAt := commonDeviceChecks (profile := profile) pg v outside GT HT valid
    let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
    (∀ a : Obs × SigningLog, score a = true →
      ∃ s n hn, innerMessage pg v a.1.output = deviceMessageAddress s n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size) →
    changedGood (fun a : Obs × SigningLog => a.1.binding) (fun _ => score) (recordPair z) = true →
    ¬searchMiss fits outside rounds F (fun p => score p.1.1) root w draws →
    validAt (F w).1.1.1 ∧ validAt (F w).1.2.1 ∧
      (∀ j, ∃ word, firstPassing (transferTest fits F (fun p => score p.1.1) root w j) draws.1 = some word ∧
        validAt (F (transferWorld w d j word)).1.1.1) ∧
      (∀ i : Option R, ∃ word, firstPassing (roleTest outside F (fun p => score p.1.1) root w (i.map rounds)) draws.2 = some word ∧
        validAt (F (fieldWorld outside w d (i.map rounds) word)).1.1.1) := by
  intro F w draws score root d validAt fits framed changed found
  have supported := registered_family_support (profile := profile) pg v outside secret outsideShake parsed wallet log z sampled
  have check (t : World limbs cfg.reps) (replay : Bool) :
      let a := if replay then (F t).1.2 else (F t).1.1
      score a = true → validAt a.1 := by
    intro a success
    exact supported_scored_at_common_hash (profile := profile) pg v indexFits outside secret outsideShake z.1
      parsed wallet log F supported t GT HT valid k schemaWidth nonce replay (framed a success) success
  simp only [changedGood,firstGood,Bool.and_eq_true] at changed
  refine ⟨check w false changed.1.1.1,check w true changed.1.2,?_,?_⟩
  · intro j
    rcases (registered_returned_words (profile := profile) pg v rounds indexFits fits outside secret outsideShake z.1
      parsed wallet log F supported (fun p => score p.1.1) w draws found).1 j with ⟨word,returned,_⟩
    exact ⟨word,returned,check _ false (transfer_partner_witness profile fits indexFits outside
      (joinedShake outsideShake z.1.1) F _ root w j draws.1 word returned).1⟩
  · intro i
    rcases (registered_returned_words (profile := profile) pg v rounds indexFits fits outside secret outsideShake z.1
      parsed wallet log F supported (fun p => score p.1.1) w draws found).2 i with ⟨word,returned,_⟩
    exact ⟨word,returned,check _ false (role_partner_witness indexFits outside F _ root w (i.map rounds)
      draws.2 word returned).1⟩

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
