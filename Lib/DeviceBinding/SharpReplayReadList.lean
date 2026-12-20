-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrefixReads

/-! Exact contents of the public lookup cache, before any presentation.
The returned list records every read in order. A repeated address has
one final reply, and counts once toward the minimum cache bound. -/

namespace DeviceBinding.SharpDate.Profile.Lookups
open AcceptedTranscript AcceptedTranscript.G2 Star Socket Honest
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable [DecidableEq Address]

private theorem step_read (a : Address) (σ : Table) (w : FieldWord) :
    (step a σ w).2 a = some (step a σ w).1 := by
  cases h : σ a <;> simp [step,h]

private theorem step_preserves (a : Address) (σ : Table) (w : FieldWord)
    {j : Address} {v : FieldWord} (old : σ j = some v) :
    (step a σ w).2 j = some v := by
  cases h : σ a with
  | none =>
    have ne : j ≠ a := fun e => by subst j; rw [h] at old; cases old
    simp [step,h,Function.update_of_ne ne,old]
  | some => simp [step,h,old]

private theorem step_occupied (a : Address) (σ : Table) (w : FieldWord) (j : Address) :
    ((step a σ w).2 j).isSome ↔ (σ j).isSome ∨ j = a := by
  by_cases e : j = a
  · subst j
    rw [step_read]
    simp
  · cases h : σ a <;> simp [step,h,e]

variable (path : List Address) (σ : Table) (ws : List FieldWord)

theorem fill_preserves {a : Address} {v : FieldWord} (old : σ a = some v) :
    (fill path σ ws).2 a = some v := by
  induction path generalizing σ ws with
  | nil => exact old
  | cons j rest ih => exact ih _ ws.tail (step_preserves j σ (ws.headD 0) old)

theorem fill_occupied (a : Address) :
    ((fill path σ ws).2 a).isSome ↔ (σ a).isSome ∨ a ∈ path := by
  induction path generalizing σ ws with
  | nil => simp [fill]
  | cons j rest ih =>
    change ((fill rest (step j σ (ws.headD 0)).2 ws.tail).2 a).isSome ↔ _
    rw [ih,step_occupied,List.mem_cons,or_assoc]

theorem fill_consistent :
    List.Forall₂ (fun a w => (fill path σ ws).2 a = some w) path (fill path σ ws).1 := by
  induction path generalizing σ ws with
  | nil => exact .nil
  | cons j rest ih =>
    exact .cons (fill_preserves rest _ ws.tail (step_read j σ (ws.headD 0)))
      (ih _ ws.tail)

theorem fill_length : (fill path σ ws).1.length = path.length :=
  (fill_consistent path σ ws).length_eq.symm

theorem fill_reply {a : Address} {v : FieldWord} (mem : (a,v) ∈ path.zip (fill path σ ws).1) :
    (fill path σ ws).2 a = some v := by
  induction path generalizing σ ws with
  | nil => simp at mem
  | cons j rest ih =>
    let t := step j σ (ws.headD 0)
    change (a,v) ∈ (j,t.1) :: rest.zip (fill rest t.2 ws.tail).1 at mem
    rcases List.mem_cons.mp mem with eq | later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact fill_preserves rest _ ws.tail (step_read a σ (ws.headD 0))
    · exact ih _ ws.tail later

theorem fill_reread {a : Address} {u v : FieldWord}
    (hu : (a,u) ∈ path.zip (fill path σ ws).1)
    (hv : (a,v) ∈ path.zip (fill path σ ws).1) : u = v :=
  Option.some.inj ((fill_reply path σ ws hu).symm.trans (fill_reply path σ ws hv))

section
variable (path : ListAt) (ws : List FieldWord) (p : Parameters)

theorem prepared_occupied (a : Address) : ((prepare path ws p).2 a).isSome ↔ a ∈ path p := by
  rw [prepare,fill_occupied]
  simp

theorem prepared_listed (a : Address) : ((prepare path ws p).2 a).isSome → a ∈ path p :=
  (prepared_occupied path ws p a).mp

theorem prepared_size_iff (m : ℕ) :
    CacheSize (prepare path ws p).2 m ↔ (path p).toFinset.card ≤ m := by
  constructor
  · rintro ⟨l,len,covered⟩
    refine le_trans (Finset.card_le_card ?_) ((List.toFinset_card_le l).trans len)
    intro a ha
    exact List.mem_toFinset.mpr (covered a
      ((prepared_occupied path ws p a).mpr (List.mem_toFinset.mp ha)))
  · intro hm
    refine ⟨(path p).toFinset.toList,by rw [Finset.length_toList]; exact hm,?_⟩
    exact fun a h => Finset.mem_toList.mpr (List.mem_toFinset.mpr (prepared_listed path ws p a h))

theorem prepared_size :
    CacheSize (prepare path ws p).2 (path p).toFinset.card :=
  (prepared_size_iff path ws p _).mpr le_rfl

end

end DeviceBinding.SharpDate.Profile.Lookups
