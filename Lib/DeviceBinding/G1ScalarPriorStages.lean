-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1RegisteredStages

/-! # Prior answers and reachability of later slots in the four-entry hybrid -/

namespace DeviceBinding.AcceptedTranscript.G1

open G2 CanonicalFourSlot Socket OracleComp OracleSpec

set_option exponentiation.threshold 1024

variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig}
variable (h : FourEntryHolderConfig L N U k Tom cfg)

/-- The real DATE lookup returns every occupied mixed cell unchanged. -/
theorem registeredDateWide_preserves_prior (cache : h.Cache)
    {out : Option (Agm.Range.Proof BLSScalar BlsG1) × h.Cache}
    (supported : out ∈ support ((registeredDateWide h).run cache)) :
    ∀ key reply, cache key = some reply → out.2 key = some reply := by
  rw [StateT.run, registeredDateWide, support_map] at supported
  obtain ⟨z, hz, rfl⟩ := supported
  simp only [dateWide, dateFromSampler_run, mem_support_bind_iff, dateFromTape,
    StateT.run_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, _, ha, rfl⟩ := hz
  exact (scalarStep_support _ _ ha).2

/-- The real pseudonym lookup preserves all earlier answers. An identity
announcement aborts before the lookup and returns the input cache. -/
theorem pseudonymStage_preserves_prior (cache : h.Cache)
    {out : Option (Pseudonym.Proof BLSScalar k) × h.Cache}
    (supported : out ∈ support (h.pseudonymStage.run cache)) :
    ∀ key reply, cache key = some reply → out.2 key = some reply := by
  simp only [FourEntryHolderConfig.pseudonymStage, pseudonymFromSampler, StateT.run_bind,
    StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at supported
  obtain ⟨mask, _, hm⟩ := supported
  by_cases zero : (Pseudonym.representation h.request.pedersen
      (h.pseudonymCfg.native h.pseudonymStatement) mask).2 = 0
  · rw [pseudonymFromMask_identity _ _ _ _ _ zero, support_pure, Set.mem_singleton_iff] at hm
    subst out
    exact fun _ _ prior => prior
  · simp only [pseudonymFromMask, zero, ite_false, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hm
    obtain ⟨_, ha, rfl⟩ := hm
    exact (scalarStep_support _ _ ha).2

variable (base : BbsVectorPrivacy.Nonzero BlsG1) (x : BLSScalar) (cache : h.Cache)

/-- A simulated slot-zero outcome cannot add a DATE key. -/
theorem date_cover_after_bbs (prior : Finset ByteArray) (cover : CoversScalarSlot 1 prior cache)
    (b : BbsStageOutput L N) (c₁ : h.Cache)
    (hb : (some b, c₁) ∈ support (((registeredStagePublic h).bbs.stageSim base x).run cache)) :
    CoversScalarSlot 1 prior c₁ := by
  intro text hit
  have same : c₁ (scalarKey 1 text) = cache (scalarKey 1 text) :=
    (registeredStagePublic h).bbs.stageSim_preserves_other base x cache (scalarKey 1 text)
      (fun payload => scalarKey_ne_of_slot_ne (by decide : (1 : Fin 3) ≠ 0) text payload) hb
  exact cover text (same ▸ hit)

/-- The BBS and DATE simulators leave the incoming pseudonym cover valid. -/
theorem pseudonym_cover_after_date (prior : Finset ByteArray) (cover : CoversScalarSlot 2 prior cache)
    (b : BbsStageOutput L N) (c₁ : h.Cache)
    (hb : (some b, c₁) ∈ support (((registeredStagePublic h).bbs.stageSim base x).run cache))
    (d : Agm.Range.Proof BLSScalar BlsG1) (c₂ : h.Cache)
    (hd : (some d, c₂) ∈ support ((registeredStagePublic h).dateStage.run c₁)) :
    CoversScalarSlot 2 prior c₂ := by
  intro text hit
  let spec := registeredStagePublic h
  have afterDate := dateSim_offSlot spec.dateCfg spec.bbs.request.pedersen spec.dateStatement
    spec.dateCyclic c₁ (scalarKey 2 text)
    (fun payload => scalarKey_ne_of_slot_ne (by decide : (2 : Fin 3) ≠ 1) text payload) hd
  have afterBbs := spec.bbs.stageSim_preserves_other base x cache (scalarKey 2 text)
    (fun payload => scalarKey_ne_of_slot_ne (by decide : (2 : Fin 3) ≠ 0) text payload) hb
  have same : c₂ (scalarKey 2 text) = cache (scalarKey 2 text) := afterDate.trans afterBbs
  exact cover text (same ▸ hit)

/-- The three simulated scalar slots preserve the original device cover.
No assumption is made about prior occupancy of any of the four slots. -/
theorem device_cover_after_pseudonym (prior : List LogicalDeviceKey)
    (cover : ∀ a, (cache (.inr a)).isSome → a ∈ prior)
    (b : BbsStageOutput L N) (c₁ : h.Cache)
    (hb : (some b, c₁) ∈ support (((registeredStagePublic h).bbs.stageSim base x).run cache))
    (d : Agm.Range.Proof BLSScalar BlsG1) (c₂ : h.Cache)
    (hd : (some d, c₂) ∈ support ((registeredStagePublic h).dateStage.run c₁))
    (p : Pseudonym.Proof BLSScalar k) (c₃ : h.Cache)
    (hp : (some p, c₃) ∈ support ((registeredStagePublic h).pseudonymStage.run c₂)) :
    ∀ a, (c₃ (.inr a)).isSome → a ∈ prior := by
  intro key hit
  let spec := registeredStagePublic h
  have afterPm := pseudonymSim_offSlot spec.pseudonymCfg spec.bbs.request.pedersen
    spec.pseudonymStatement c₂ (.inr key) (fun text => (scalarKey_ne_device 2 text key).symm) hp
  have afterDate := dateSim_offSlot spec.dateCfg spec.bbs.request.pedersen spec.dateStatement
    spec.dateCyclic c₁ (.inr key) (fun text => (scalarKey_ne_device 1 text key).symm) hd
  have afterBbs := spec.bbs.stageSim_preserves_other base x cache (.inr key)
    (fun text => (scalarKey_ne_device 0 text key).symm) hb
  have same : c₃ (.inr key) = cache (.inr key) := afterPm.trans (afterDate.trans afterBbs)
  exact cover key (same ▸ hit)

end DeviceBinding.AcceptedTranscript.G1
