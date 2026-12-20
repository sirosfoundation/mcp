-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyResponse

/-! A one-cell public simulator can guess a fresh reply class or
one of finitely many cached values. The simulation price is independent
of both the cell and the internal acceptance decision. -/

namespace Socket.Credential.Screen
open OracleComp OracleSpec ENNReal
set_option maxHeartbeats 950000
set_option maxRecDepth 8192
variable {A C : Type} (book : Finset C)

abbrev Item := Option {w : C // w ∈ book}
noncomputable local instance : SampleableType (Item book) := SampleableType.ofFintype _
def word (t : Item book) : Option C := t.map Subtype.val
private theorem word_inj : Function.Injective (word book) := by
  intro a b
  cases a with
  | none =>
    cases b
    · exact fun _ => rfl
    · intro h
      cases h
  | some a =>
    cases b with
    | none =>
      intro h
      cases h
    | some b =>
      intro h
      exact congrArg some (Subtype.ext (Option.some.inj h))

private theorem item (a : Option C) (ha : ∀ w, a = some w → w ∈ book) :
    ∃ t, word book t = a := by
  cases a with
  | none => exact ⟨none,rfl⟩
  | some w => exact ⟨some ⟨w,ha w rfl⟩,rfl⟩


noncomputable def draw : ProbComp (Option C) := word book <$> ($ᵗ Item book)

noncomputable def priced (out : A) : ProbComp (Option A) := do
  let t ← $ᵗ Item book
  pure (if t = none then some out else none)

noncomputable def price : ℝ≥0∞ := ((book.card + 1 : ℕ) : ℝ≥0∞)⁻¹

theorem single [DecidableEq C] (label : Option C) (ok : ∀ a, label = some a → a ∈ book)
    (perform : Option C → ProbComp A) :
    (draw book >>= fun i => if i = label then some <$> perform i else pure none) =ᵈ
      (perform label >>= priced book) := by
  obtain ⟨correct,h⟩ := item book label ok
  let e := Equiv.swap (none : Item book) correct
  let run (t : Item book) : ProbComp (Option A) :=
    if word book t = label then some <$> perform (word book t) else pure none
  have swap := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).bind_left run
  rw [draw,bind_map_left]
  refine swap.symm.trans ?_
  rw [bind_map_left]
  unfold priced
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _).symm
  apply EvalDistEq.bind_right
  intro t
  by_cases hit : t = none
  · subst t
    simp only [e,Equiv.swap_apply_left,h,ite_true,map_eq_bind_pure_comp]
    exact EvalDistEq.rfl
  · have miss : word book (e t) ≠ label := fun a =>
      hit (e.injective (((word_inj book) (a.trans h.symm)).trans
        (Equiv.swap_apply_left _ _).symm))
    simp only [ite_eq_right miss,ite_eq_right hit]
    exact (EvalDistEq.bind_const _ _).symm

theorem selected (draw : ProbComp A) (E : Option A → Prop) (h : ¬ E none) :
    Pr{let z ← draw >>= priced book}[E z] = price book * Pr{let z ← draw}[E (some z)] := by
  have move : (draw >>= priced book) =ᵈ
      (do let t ← $ᵗ (Item book)
          let a ← draw
          pure (if t = none then some a else none)) := EvalDistEq.bind_bind_swap _ _ _
  rw [move.prEvent_eq,prEvent_bind_eq_sum_fintype,Finset.sum_eq_single (none : Item book)]
  · have size : Fintype.card (Item book) = book.card + 1 := by
      simp only [Item,Fintype.card_option,Fintype.card_coe]
    simp only [ite_true,SampleableType.prEvent_uniformSample_eq_singleton,size,
      price]
    have re : (draw >>= fun a => pure (some a)) = (some <$> draw) := by
      rw [map_eq_bind_pure_comp]
      rfl
    rw [re,prEvent_map]
  · intro t _ miss
    simp only [ite_eq_right miss]
    apply mul_eq_zero_of_right
    exact (prEvent_eq_zero_iff _ _).mpr (by simp [h])
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

end Socket.Credential.Screen
