-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyScreen

/-! A finite public set of previous words gives a smaller guessing
alphabet. A uniform draw on its threefold product with one extra label
per coordinate guesses the three cache states independently. A correct
triple of labels reproduces the cached or fresh law, with a price
depending only on the size of the public set. -/

namespace DeviceBinding.SharpDate.Privacy.Alphabet
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev Labels := Option FieldWord × Option FieldWord × Option FieldWord
abbrev Words := FieldWord × FieldWord × FieldWord

def empty : Labels := (none,none,none)

def supply (labels : Labels) : ProbComp Words := do
  let x ← Screen.draw labels.1
  let y ← Screen.draw labels.2.1
  let z ← Screen.draw labels.2.2
  pure (x,y,z)

variable {A : Type} (book : Finset FieldWord)

def valid (labels : Labels) : Prop :=
  (∀ w, labels.1 = some w → w ∈ book) ∧ (∀ w, labels.2.1 = some w → w ∈ book) ∧
  (∀ w, labels.2.2 = some w → w ∈ book)

theorem valid_mk (a b c : Option FieldWord)
    (ha : ∀ w, a = some w → w ∈ book) (hb : ∀ w, b = some w → w ∈ book)
    (hc : ∀ w, c = some w → w ∈ book) : valid book (a,b,c) := ⟨ha,hb,hc⟩

private abbrev Item := Option {w : FieldWord // w ∈ book}
private abbrev Cube := Item book × Item book × Item book
private def zero : Cube book := (none,none,none)
noncomputable local instance : SampleableType (Cube book) := SampleableType.ofFintype _

private def word (t : Item book) : Option FieldWord := t.map Subtype.val
private def read (t : Cube book) : Labels :=
  (word book t.1,word book t.2.1,word book t.2.2)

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

private theorem read_inj : Function.Injective (read book) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  simp only [read,Prod.mk.injEq] at h
  exact Prod.ext (word_inj book h.1)
    (Prod.ext (word_inj book h.2.1) (word_inj book h.2.2))

private theorem item (a : Option FieldWord) (ha : ∀ w, a = some w → w ∈ book) :
    ∃ t, word book t = a := by
  cases a with
  | none => exact ⟨none,rfl⟩
  | some w => exact ⟨some ⟨w,ha w rfl⟩,rfl⟩

private theorem represents (labels : Labels) (ok : valid book labels) :
    ∃ t, read book t = labels := by
  obtain ⟨a,ha⟩ := item book labels.1 ok.1
  obtain ⟨b,hb⟩ := item book labels.2.1 ok.2.1
  obtain ⟨c,hc⟩ := item book labels.2.2 ok.2.2
  exact ⟨(a,b,c),Prod.ext ha (Prod.ext hb hc)⟩

noncomputable def guesses : ProbComp (Labels × Words) := do
  let t ← $ᵗ (Cube book)
  let labels := read book t
  let z ← supply labels
  pure (labels,z)

noncomputable def priced (out : A) : ProbComp (Option A) := do
  let t ← $ᵗ (Cube book)
  pure (if t = zero book then some out else none)

noncomputable def price : ℝ≥0∞ := (((book.card + 1 : ℕ) : ℝ≥0∞)^3)⁻¹

theorem triple (labels : Labels) (ok : valid book labels) (f : Words → A) :
    (do let g ← guesses book; pure (if g.1 = labels then some (f g.2) else none)) =ᵈ
      (supply labels >>= fun z => priced book (f z)) := by
  obtain ⟨correct,h⟩ := represents book labels ok
  let e := Equiv.swap (zero book) correct
  let run (t : Cube book) : ProbComp (Option A) := do
    let z ← supply (read book t)
    pure (if read book t = labels then some (f z) else none)
  have swap := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).bind_left run
  simp only [guesses,bind_assoc,pure_bind]
  refine swap.symm.trans ?_
  rw [bind_map_left]
  unfold priced
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _).symm
  apply EvalDistEq.bind_right
  intro t
  by_cases hit : t = zero book
  · subst t
    simp only [e,Equiv.swap_apply_left,h,ite_true]
    exact EvalDistEq.refl _
  · have miss : read book (e t) ≠ labels := fun s =>
      hit (e.injective (((read_inj book) (s.trans h.symm)).trans
        (Equiv.swap_apply_left _ _).symm))
    simp only [ite_eq_right miss,ite_eq_right hit]
    exact (EvalDistEq.bind_const _ _).trans (EvalDistEq.bind_const _ _).symm

theorem selected (draw : ProbComp A) (E : Option A → Prop) (h : ¬ E none) :
    Pr{let z ← draw >>= priced book}[E z] = price book * Pr{let z ← draw}[E (some z)] := by
  have move : (draw >>= priced book) =ᵈ
      (do let t ← $ᵗ (Cube book)
          let a ← draw
          pure (if t = zero book then some a else none)) := EvalDistEq.bind_bind_swap _ _ _
  rw [move.prEvent_eq,prEvent_bind_eq_sum_fintype,Finset.sum_eq_single (zero book)]
  · have size : Fintype.card (Cube book) = (book.card + 1) ^ 3 := by
      simp only [Cube,Item,Fintype.card_prod,Fintype.card_option,Fintype.card_coe]
      ring
    simp only [ite_true,SampleableType.prEvent_uniformSample_eq_singleton,size,
      Nat.cast_pow,price]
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

end DeviceBinding.SharpDate.Privacy.Alphabet
