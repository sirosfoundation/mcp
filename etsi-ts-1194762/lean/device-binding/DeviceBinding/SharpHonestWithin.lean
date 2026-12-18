-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayPositions

/-! A scan through a fixed prior may skip reads or move their pivots.
In all cases the fused fresh-input log remains without duplicates and
contains only addresses from the fixed set of three. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal Socket.Credential Rewinding

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (k : Fin 3 → Address)

def Within (s : State) : Prop :=
  s.1.2.Nodup ∧ ∀ a ∈ s.1.2, (∃ i, ((),k i) = a) ∧ ∃ y, s.1.1 a = some y

theorem Within.length [DecidableEq Address] {s : State} (h : Within k s) :
    s.1.2.length ≤ 3 := by
  let f (i : Fin 3) := ((),k i)
  have incl : s.1.2.toFinset ⊆ Finset.univ.image f := by
    intro a ha
    obtain ⟨i,hi⟩ := (h.2 a (List.mem_toFinset.mp ha)).1
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  rw [← List.toFinset_card_of_nodup h.1]
  exact (Finset.card_le_card incl).trans (Finset.card_image_le.trans (by simp))

variable (start : Honest.Table) (c : Row)

def part : OracleComp (VSpec Address FieldWord) Words :=
  simulateQ liftImpl (simulateQ (cacheFirst start) (WordReader.collect (R := FieldWord) k))

variable [DecidableEq Address]

theorem within_step (i : Fin 3) {s : State} (hs : Within k s)
    {z : FieldWord × State}
    (hz : z ∈ support ((simulateQ (fusedImpl c)
      (simulateQ liftImpl (cacheFirst start (.inr (k i))))).run s)) : Within k z.2 := by
  cases h : start (k i) with
  | some v =>
    simp only [cacheFirst,h,simulateQ_pure,StateT.run_pure,support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs
  | none =>
    simp only [cacheFirst,h,simulateQ_spec_query,liftImpl] at hz
    rcases mem_support_fusedImpl c (.inr ((),k i)) s hz with eq | ⟨a,ha,miss,eq⟩
    · rw [eq]
      exact hs
    cases ha
    have fresh : ((),k i) ∉ s.1.2 := by
      intro present
      obtain ⟨y,hy⟩ := (hs.2 _ present).2
      rw [miss] at hy
      cases hy
    rw [eq]
    refine ⟨?_,?_⟩
    · change (s.1.2 ++ [((),k i)]).Nodup
      rw [List.nodup_append_comm]
      exact List.nodup_cons.mpr ⟨fresh,hs.1⟩
    · intro a ha
      rcases List.mem_append.mp ha with old | new
      · obtain ⟨hi,v,hv⟩ := hs.2 _ old
        have ne : a ≠ ((),k i) := fun e => fresh (e ▸ old)
        exact ⟨hi,v,(QueryCache.cacheQuery_of_ne _ _ ne).trans hv⟩
      · rw [List.mem_singleton.mp new]
        exact ⟨⟨i,rfl⟩,_,QueryCache.cacheQuery_self _ _ _⟩

theorem within_part {s : State} (hs : Within k s) {z : Words × State}
    (hz : z ∈ support ((simulateQ (fusedImpl c) (part k start)).run s)) : Within k z.2 := by
  simp only [part,WordReader.collect,WordReader.ask,seqFin,simulateQ_bind,
    simulateQ_spec_query,simulateQ_pure,StateT.run_bind,StateT.run_pure,
    mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨a,ha,_,⟨b,hb,_,⟨u,hu,_,rfl,rfl⟩,rfl⟩,rfl⟩ := hz
  exact within_step k start c 2 (within_step k start c 1
    (within_step k start c 0 hs ha) hb) hu

end DeviceBinding.SharpDate.Replay.HonestRun
