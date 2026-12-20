-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryObservedRecovery

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting Socket CanonicalFourSlot AuxiliaryTrials

structure SelectedViews (A : Type) (n : Nat) (R : Type) where
  original : A
  physical : A
  transfer : Fin n → A
  field : Option R → A

def selectedViews {A R : Type} {n m bits T U : Nat} (fits : bits ≤ 256) (outside : ByteArray → BindingDigest)
    (rounds : R → SMRound) (score : A × SigningLog → Bool) (root : A → BindingDigest)
    (z : SearchRecord A n m T U) : SelectedViews A n R :=
  let F := z.2.1.1
  let w := z.2.1.2
  let draws := z.2.2
  let sc := fun p : PhysicalReport A A => score p.1.1
  let rt := fun p : PhysicalReport A A => root p.1.1.1
  let d := rt (F w)
  ⟨(F w).1.1.1,(F w).1.2.1,
    fun j => (F (transferWorld w d j (transferPick fits F sc rt w draws j))).1.1.1,
    fun i => (F (fieldWorld outside w d (i.map rounds) (fieldPick outside rounds F sc rt w draws i))).1.1.1⟩

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- All the local checks and challenge differences needed for recovery,
on the very same selected outputs. No auxiliary transcript is assumed. -/
theorem selected_views_verify {R : Type} (rounds : R → SMRound) (indexFits : limbs*cfg.reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (parsed : ParsedBindingTail pg v) (wallet : OracleComp Client Out) (log : SigningLog)
    (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    {T U : Nat} (z : SearchRecord Obs limbs cfg.reps T U)
    (sampled : z ∈ support (registeredSearch (profile := profile) pg v outside secret outsideShake parsed wallet log T U)) :
    let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
    let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
    let a := selectedViews fits outside rounds score (fun o => o.binding) z
    let check := commonDeviceChecks (profile := profile) pg v outside GT HT valid
    let word := fun o => (observationAnswer profile valid o).2
    (∀ o : Obs × SigningLog, score o = true →
      ∃ s n hn, innerMessage pg v o.1.output = deviceMessageAddress s n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size) →
    changedGood (fun o : Obs × SigningLog => o.1.binding) (fun _ => score) (recordPair z) = true →
    ¬searchMiss fits outside rounds z.2.1.1 (fun p => score p.1.1) (fun p => p.1.1.1.binding) z.2.1.2 z.2.2 →
    (check a.original ∧ check a.physical ∧ (∀ j, check (a.transfer j)) ∧ ∀ i, check (a.field i)) ∧
    (∀ j, ∃ t, (word a.original).transfer j t ≠ (word (a.transfer j)).transfer j t) ∧
    fieldChallenge (word a.original).link ≠ fieldChallenge (word (a.field none)).link ∧
    (∀ i, profile = .separatePA → paChallenge (word a.original) (rounds i) ≠ paChallenge (word (a.field (some i))) (rounds i)) ∧
    ∃ i, (word a.original).smBit i ≠ (word a.physical).smBit i := by
  intro fits score a check word framed changed found
  have supported := registered_family_support (profile := profile) pg v outside secret outsideShake parsed wallet log z sampled
  obtain ⟨orig,physical,tr,fields⟩ := registered_schedule_device_checks (profile := profile)
    pg v rounds indexFits outside secret outsideShake parsed wallet log GT HT valid k schemaWidth nonce z sampled framed changed found
  obtain ⟨diff,roles⟩ := registered_returned_words (profile := profile) pg v rounds indexFits fits outside secret
    outsideShake z.1 parsed wallet log z.2.1.1 supported (fun p => score p.1.1) z.2.1.2 z.2.2 found
  have bit := (registered_physical_round (profile := profile) pg v (fits.trans (by decide)) outside secret
    outsideShake z.1 parsed wallet log z.2.1.1 supported (fun _ => score) z.2.1.2 changed).1
  refine ⟨⟨orig,physical,fun j => ?_,fun i => ?_⟩,fun j => ?_,?_,fun i h => ?_,bit⟩
  · exact on_returned (fun _ => 0) (tr j)
  · exact on_returned 0 (fields i)
  · exact on_returned (fun _ => 0) (diff j)
  · exact on_returned 0 (roles none)
  · exact (on_returned 0 (roles (some i))) h

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
