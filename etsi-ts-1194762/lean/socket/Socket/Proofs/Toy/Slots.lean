-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Slot.Derived

/-!
# P1.25 Non-vacuity: toy plugins for slots 1 and 2

Schnorr's proof of a discrete logarithm, in the compact form `(c, z)` (first message
`z·g − c·s`), restated here (VCV-io's `Schemes/Schnorr` is not in the built package set). Its
meaning: no commitments, the witness `x` with `x·g = s`.

- **Slot 1** (`toySlot1 := slot1 id 1`, challenges in `F`): `toySlot1_bound` (`ell = 1`) and
  `schnorr_pairSound` (`PairSound`).
- **Slot 2** (`toySlot2`, answers `Root × F`, the sub-challenge the second component, compatible
  when the sub-challenges differ, `ell = |Root|`): `toySlot2_bound` and `schnorr2_pairSound`.
-/

namespace Socket.Toy

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Schnorr's compact proof `(c, z)` for the key `key s` of a statement `s`, with challenge
view `view`. -/
def schnorrFS {Stmt Chal : Type} (g : G) (key : Stmt → G) (view : Chal → F) :
    CompactFS Stmt (Chal × F) G Chal where
  checks _ _ := true
  firstMsg s π := π.2 • g - view π.1 • key s
  chal _ π := π.1

/-- The witness from two transcripts with different challenge views. -/
def schnorrWit {Chal : Type} (view : Chal → F) (π₁ π₂ : Chal × F) : F :=
  (π₁.2 - π₂.2) * (view π₁.1 - view π₂.1)⁻¹

theorem schnorrWit_spec {Stmt Chal : Type} (g : G) (key : Stmt → G) (view : Chal → F) (s : Stmt)
    (π₁ π₂ : Chal × F)
    (hfm : (schnorrFS g key view).firstMsg s π₁ = (schnorrFS g key view).firstMsg s π₂)
    (hne : view π₁.1 ≠ view π₂.1) : schnorrWit view π₁ π₂ • g = key s := by
  simp only [schnorrFS] at hfm
  have h : (π₁.2 - π₂.2) • g = (view π₁.1 - view π₂.1) • key s := by
    rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add]
    rw [sub_eq_sub_iff_add_eq_add] at hfm
    rw [hfm, add_comm]
  have hne' : view π₁.1 - view π₂.1 ≠ 0 := sub_ne_zero.mpr hne
  rw [schnorrWit, mul_comm, mul_smul, h, ← mul_smul, inv_mul_cancel₀ hne', one_smul]

/-- The meaning of a Schnorr plugin: no commitments, knowledge of the discrete logarithm. -/
abbrev schnorrMeaning {Stmt : Type} (g : G) (key : Stmt → G) : Meaning F G Stmt where
  commits _ := []
  iss _ _ := True
  Wit := F
  rel := fun s _ (w : F) => w • g = key s
  Brk := Empty
  breaks _ b := b.elim

/-- Its extractor. -/
def schnorrExt {Stmt Chal : Type} (g : G) (key : Stmt → G) (view : Chal → F) :
    Stmt → Chal × F → Chal × F → (schnorrMeaning (F := F) g key).Result :=
  fun _ π₁ π₂ => .inl ([], (schnorrWit (F := F) view π₁ π₂ : F))

/-- Slot 1 with scalar challenges: compatible when different, `ell = 1`. -/
def toySlot1 [DecidableEq F] : PairSlot F := slot1 id 1

omit [Field F] in
theorem toySlot1_bound [Fintype F] [DecidableEq F] : (toySlot1 (F := F)).Bound := by
  intro c
  refine ⟨by simp only [toySlot1, slot1, id, ne_eq, not_true_eq_false, decide_false], ?_⟩
  have : (Finset.univ.filter fun x => (toySlot1 (F := F)).compat c x = false) = {c} := by
    ext x
    simp only [toySlot1, slot1, id, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, decide_eq_false_iff_not, not_not]
    exact eq_comm
  rw [this, Finset.card_singleton]
  rfl

/-- **Slot 1: Schnorr is 2-special sound with compatibility.** -/
theorem schnorr_pairSound [DecidableEq F] {Stmt : Type} (g : G) (key : Stmt → G)
    (pg : PedGens G) :
    PairSound (schnorrFS g key (id : F → F)) (toySlot1 (F := F)) (schnorrMeaning g key) pg
      (schnorrExt g key id) := by
  intro s π₁ π₂ h
  refine ⟨List.Forall₂.nil, fun _ => ?_⟩
  exact schnorrWit_spec g key id s π₁ π₂ h.1.2.2.1 h.1.2.2.2

/-- Slot 2 with answers `Root × F`: the sub-challenge is the second component, compatible when
different, `ell = |Root|`. -/
def toySlot2 (Root : Type) [Fintype Root] [DecidableEq F] : DerivedSlot (Root × F) where
  Root := Root
  Sub := F
  root := Prod.fst
  sub := Prod.snd
  compat a b := decide (a ≠ b)
  ell := Fintype.card Root

omit [Field F] in
theorem toySlot2_bound (Root : Type) [Fintype Root] [DecidableEq Root] [Fintype F]
    [DecidableEq F] :
    (toySlot2 (F := F) Root).toPair.Bound := by
  intro c
  refine ⟨by simp [toySlot2, DerivedSlot.toPair], ?_⟩
  have : (Finset.univ.filter fun x => (toySlot2 (F := F) Root).toPair.compat c x = false) =
      Finset.univ.image fun r : Root => (r, c.2) := by
    ext x
    simp only [toySlot2, DerivedSlot.toPair, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, decide_eq_false_iff_not, not_not]
    constructor
    · intro hx
      exact ⟨x.1, by rw [hx]⟩
    · rintro ⟨r, rfl⟩
      rfl
  rw [this]
  exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)

/-- **Slot 2: Schnorr on the sub-challenge is 2-special sound with compatibility.** -/
theorem schnorr2_pairSound (Root : Type) [Fintype Root] [DecidableEq F] {Stmt : Type} (g : G)
    (key : Stmt → G) (pg : PedGens G) :
    PairSound (schnorrFS g key Prod.snd) (toySlot2 (F := F) Root).toPair (schnorrMeaning g key) pg
      (schnorrExt g key Prod.snd) := by
  intro s π₁ π₂ h
  refine ⟨List.Forall₂.nil, fun _ => ?_⟩
  have hc := h.2
  simp only [toySlot2, DerivedSlot.toPair, decide_eq_true_eq] at hc
  exact schnorrWit_spec g key Prod.snd s π₁ π₂ h.1.2.2.1 hc

end Socket.Toy
