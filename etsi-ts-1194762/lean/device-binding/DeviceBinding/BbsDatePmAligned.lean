-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePmMask

/-! # The real BBS and DATE output supplies the input to the PM step

Reblinding is performed once. A successful response of the two-slot
wallet contains exactly the tuple committed at this preparation.
This property holds for every initial cache. -/

namespace DeviceBinding.BbsDatePm.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {L N U k : ℕ} {Msg : Type} (C : Config L N k Msg)
  (p : C.toConfig.Single U) (w : Witness BLSScalar BlsG1 U N)
local notation "Mask" => Pseudonym.Openings BLSScalar k
local notation "PairView" => BbsDate.Decorated (BbsDate.Packet L N Msg)
local notation "Triple" => Decorated (Packet L N k Msg)

open BbsDate.Config.Single
local notation "Coins₂" => BbsDate.Config.Single.Coins N

theorem on_preparation (ok : C.ValidSeed p w) (r : Coins₂) :
    C.ValidSeed (p.install (p.actual w r)) (opened w r) := by
  exact ⟨ok.count,ok.op,ok.bp,ok.nz,ok.diff,ok.nonzero⟩

theorem launch_aligned (r : Coins₂) (σ : Table) {z : Result L N Msg}
    (h : z ∈ support (p.launch w σ r)) {o : PairView} (present : z.1 = some o) :
    C.Aligned p (opened w r) o := by
  classical
  unfold launch at h
  split at h
  · simp only [BbsDate.Config.Single.run,mem_support_bind_iff] at h
    obtain ⟨u,_,t,_,h⟩ := h
    unfold play at h
    split at h
    · simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
      obtain ⟨_,_,_,_,rfl⟩ := h
      dsimp only at present
      split at present
      · cases present
        intro i
        rfl
      · contradiction
    · obtain rfl := (Set.mem_singleton_iff.mp (by simpa only [support_pure] using h))
      contradiction
  · rw [support_pure,Set.mem_singleton_iff] at h
    subst z
    contradiction

def embed : BbsDate.Addresses → Addresses := fun a =>
  if a.1 = 0 then .inl a.2 else .inr (0,a.2)

abbrev PMTable := Cache ByteArray FieldWord
abbrev State := BbsDate.Config.Single.Table × PMTable
def cache (t : State) : Cache Addresses FieldWord
  | .inl b => t.1 (0,b)
  | .inr (i,b) => if i = 0 then t.1 (1,b) else t.2 b

theorem mapped (t : State) (a : BbsDate.Addresses) :
    cache t (embed a) = t.1 a := by
  rcases a with ⟨i,b⟩
  fin_cases i <;> rfl

theorem pm_cell (t : State) (v : ByteArray) : cache t (.inr (1,v)) = t.2 v := rfl

theorem preserves (t t' : State)
    (h₁ : ∀ i w, t.1 i = some w → t'.1 i = some w)
    (h₂ : ∀ i w, t.2 i = some w → t'.2 i = some w) :
    ∀ i w, cache t i = some w → cache t' i = some w := by
  rintro (v|⟨j,v⟩) a ha
  · exact h₁ (0,v) a ha
  · fin_cases j
    · exact h₁ (1,v) a ha
    · exact h₂ v a ha

end DeviceBinding.BbsDatePm.Config
