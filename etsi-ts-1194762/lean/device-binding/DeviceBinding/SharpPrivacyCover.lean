-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyAlphabet

/-! A public list of prior addresses suffices to form the set of old
reply words. Duplicates are removed. A size proof by itself gives only
an existential list, not a way to enumerate the public addresses. -/

namespace DeviceBinding.SharpDate.Privacy.Cover
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (start : Honest.Table) (keys : List Address)

def book : Finset FieldWord := (keys.filterMap start).toFinset

theorem mem_iff (v : FieldWord) :
    v ∈ book start keys ↔ ∃ j ∈ keys, start j = some v := by
  rw [book,List.mem_toFinset,List.mem_filterMap]

theorem card_le : (book start keys).card ≤ keys.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le start keys)

theorem lower {m : ℕ} (size : keys.length ≤ m) :
    (((m + 1 : ℕ) : ℝ≥0∞) ^ 3)⁻¹ ≤ Alphabet.price (book start keys) := by
  apply ENNReal.inv_le_inv.mpr
  apply pow_le_pow_left'
  exact Nat.cast_le.mpr (Nat.add_le_add_right ((card_le start keys).trans size) 1)

/-- This conclusion is the defining property of Supplied.Covers. -/
theorem covers (listed : ∀ j, (start j).isSome → j ∈ keys) :
    ∀ j v, start j = some v → v ∈ book start keys := by
  intro j v hit
  exact (mem_iff start keys v).mpr ⟨j,listed j (by rw [hit]; rfl),hit⟩

theorem independent (more : List Address)
    (first : ∀ j, (start j).isSome → j ∈ keys)
    (second : ∀ j, (start j).isSome → j ∈ more) :
    book start keys = book start more := by
  ext v
  constructor
  · intro h
    obtain ⟨j,_,hit⟩ := (mem_iff start keys v).mp h
    exact covers start more second j v hit
  · intro h
    obtain ⟨j,_,hit⟩ := (mem_iff start more v).mp h
    exact covers start keys first j v hit

theorem of_size {m : ℕ} (size : CacheSize start m) :
    ∃ l : List Address, l.length ≤ m ∧
      (∀ j v, start j = some v → v ∈ book start l) ∧ (book start l).card ≤ m ∧
      (((m + 1 : ℕ) : ℝ≥0∞) ^ 3)⁻¹ ≤ Alphabet.price (book start l) := by
  obtain ⟨l,len,listed⟩ := size
  exact ⟨l,len,covers start l listed,(card_le start l).trans len,lower start l len⟩

end DeviceBinding.SharpDate.Privacy.Cover
