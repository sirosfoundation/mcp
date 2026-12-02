-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.Challenges
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Push

/-! # Incompatible challenges for the A.7.2 device profiles -/

namespace DeviceBinding
open scoped BigOperators Classical

set_option exponentiation.threshold 1024

/-- The number of raw words used by one hash-to-field call. -/
def fieldWordCount : Nat := 2 ^ 384

/-- The ceiling of `2^384 / modulus` for a positive modulus. -/
def wordModulusFibreCeiling (modulus : Nat) : Nat := (fieldWordCount - 1) / modulus + 1

/-- The ceiling of 2^384 divided by the P-256 coordinate-field modulus. -/
def fieldFibreCeiling : Nat := wordModulusFibreCeiling coordinatePrime

private def wordQuotient (modulus : Nat) (word : FieldWord) : Fin (wordModulusFibreCeiling modulus) :=
  ⟨word.val / modulus, Nat.lt_succ_of_le (Nat.div_le_div_right
    (Nat.le_sub_one_of_lt (show word.val < fieldWordCount from word.isLt)))⟩

private theorem word_eq_of_modulus_of_quotient {modulus : Nat} {a b : FieldWord}
    (hmod : a.val % modulus = b.val % modulus)
    (hquot : wordQuotient modulus a = wordQuotient modulus b) : a = b := by
  have hdiv := congrArg Fin.val hquot
  change a.val / modulus = b.val / modulus at hdiv
  apply Fin.ext
  calc
    a.val = a.val % modulus + modulus * (a.val / modulus) :=
      (Nat.mod_add_div a.val modulus).symm
    _ = b.val % modulus + modulus * (b.val / modulus) := by rw [hmod, hdiv]
    _ = b.val := Nat.mod_add_div b.val modulus

/-- The size of one residue fibre of a uniform raw 48-byte word. -/
theorem wordModulo_fibre_le (modulus : Nat) (centre : FieldWord) :
    (Finset.univ.filter fun w : FieldWord => w.val % modulus = centre.val % modulus).card ≤
      wordModulusFibreCeiling modulus := by
  classical
  rw [← Fintype.card_subtype]
  simpa only [Fintype.card_fin] using
    (Fintype.card_le_of_injective
      (fun w : { w : FieldWord // w.val % modulus = centre.val % modulus } =>
        wordQuotient modulus w.val)
      (fun x y h => Subtype.ext (word_eq_of_modulus_of_quotient
        (x.property.trans y.property.symm) h)))

private def fieldWordQuotient (word : FieldWord) : Fin fieldFibreCeiling :=
  wordQuotient coordinatePrime word

private theorem fieldWord_eq_of_challenge_of_quotient {a b : FieldWord}
    (hmod : fieldChallenge a = fieldChallenge b)
    (hquot : fieldWordQuotient a = fieldWordQuotient b) : a = b :=
  word_eq_of_modulus_of_quotient hmod hquot

theorem fieldChallenge_fibre_le (centre : FieldWord) :
    (Finset.univ.filter fun w => fieldChallenge w = fieldChallenge centre).card ≤
      fieldFibreCeiling := wordModulo_fibre_le coordinatePrime centre

private abbrev TransferRows (limbs reps bits : Nat) :=
  Fin limbs → Fin reps → Fin (2 ^ bits)

private abbrev SMWords (p : Profile) :=
  (SMRound → Bool) × PAWords p

instance (p : Profile) : Fintype (PAWords p) := by
  cases p <;> unfold PAWords <;> infer_instance

private def challengeWordsEquiv (p : Profile) (limbs reps bits : Nat) :
    ChallengeWords p limbs reps bits ≃
      TransferRows limbs reps bits × FieldWord × FieldWord × SMWords p where
  toFun c := (c.transfer, c.onCurve, c.link, c.smBit, c.pa)
  invFun v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩
  left_inv := by intro c; rfl
  right_inv := by intro c; rfl

instance (p : Profile) (limbs reps bits : Nat) : Fintype (ChallengeWords p limbs reps bits) :=
  Fintype.ofEquiv _ (challengeWordsEquiv p limbs reps bits).symm

private theorem challengeWords_eq {p : Profile} {limbs reps bits : Nat}
    {a b : ChallengeWords p limbs reps bits}
    (tr : a.transfer = b.transfer) (oc : a.onCurve = b.onCurve) (lk : a.link = b.link)
    (sm : a.smBit = b.smBit) (pa : a.pa = b.pa) : a = b := by
  exact (challengeWordsEquiv p limbs reps bits).injective
    (by simp only [challengeWordsEquiv, Equiv.coe_fn_mk, tr, oc, lk, sm, pa])

/-- The number of repetition vectors for one limb. -/
def transferRowCount (reps bits : Nat) : Nat := (2 ^ bits) ^ reps

/-- The number of possible SM word vectors in the tuple oracle. -/
def smWordCount : Profile → Nat
  | .sharedBit => 2 ^ 128
  | .separatePA => (2 * fieldWordCount) ^ 128

/-- An upper bound for SM answers with no usable fork in any single round. -/
def smIncompatibleCount : Profile → Nat
  | .sharedBit => 1
  | .separatePA => (fieldWordCount + fieldFibreCeiling) ^ 128

private theorem card_transferRows (limbs reps bits : Nat) :
    Fintype.card (TransferRows limbs reps bits) = transferRowCount reps bits ^ limbs := by
  simp only [TransferRows, Fintype.card_pi_const, Fintype.card_fin, transferRowCount]

private theorem card_fieldWord : Fintype.card FieldWord = fieldWordCount := Fintype.card_fin _

private theorem card_fieldQuotient : Fintype.card (Fin fieldFibreCeiling) = fieldFibreCeiling :=
  Fintype.card_fin _

private theorem card_paWords_shared : Fintype.card (PAWords .sharedBit) = 1 := by
  exact (Fintype.card_congr (show PAWords .sharedBit ≃ Unit from Equiv.refl Unit)).trans
    Fintype.card_unit

private theorem card_paWords_separate :
    Fintype.card (PAWords .separatePA) = fieldWordCount ^ 128 := by
  calc
    _ = Fintype.card (Fin 128 → FieldWord) :=
      Fintype.card_congr
        (show PAWords .separatePA ≃ (Fin 128 → FieldWord) from Equiv.refl _)
    _ = _ := by rw [Fintype.card_pi_const, card_fieldWord]

private theorem card_smWords (p : Profile) : Fintype.card (SMWords p) = smWordCount p := by
  have hbit : Fintype.card (SMRound → Bool) = 2 ^ 128 := by
    rw [Fintype.card_pi_const, Fintype.card_bool]
  rw [Fintype.card_prod, hbit]
  cases p
  · rw [card_paWords_shared, Nat.mul_one, smWordCount]
  · rw [card_paWords_separate, smWordCount, Nat.mul_pow]

/-- Cardinality of the independent raw-word answer space of a fixed profile. -/
theorem card_challengeWords (p : Profile) (limbs reps bits : Nat) :
    Fintype.card (ChallengeWords p limbs reps bits) =
      transferRowCount reps bits ^ limbs * fieldWordCount ^ 2 * smWordCount p := by
  rw [Fintype.card_congr (challengeWordsEquiv p limbs reps bits),
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    card_transferRows, card_fieldWord, card_smWords, pow_two]
  ac_rfl

private theorem card_filter_le_of_injective {α β : Type} [Fintype α] [Fintype β]
    (p : α → Prop) [DecidablePred p] (f : { x // p x } → β) (hf : Function.Injective f) :
    (Finset.univ.filter p).card ≤ Fintype.card β := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_le_of_injective f hf

private def fieldCollisionCount (p : Profile) (limbs reps bits : Nat) : Nat :=
  fieldFibreCeiling * fieldWordCount * transferRowCount reps bits ^ limbs * smWordCount p

private def limbCollisionCount (p : Profile) (limbs reps bits : Nat) : Nat :=
  transferRowCount reps bits ^ (limbs - 1) * fieldWordCount ^ 2 * smWordCount p

private def smCollisionCount (p : Profile) (limbs reps bits : Nat) : Nat :=
  transferRowCount reps bits ^ limbs * fieldWordCount ^ 2 * smIncompatibleCount p

private theorem card_fieldCollisionSpace (p : Profile) (limbs reps bits : Nat) :
    Fintype.card ((Fin fieldFibreCeiling × FieldWord) × TransferRows limbs reps bits × SMWords p)
      = fieldCollisionCount p limbs reps bits := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_fieldQuotient,
    card_fieldWord, card_transferRows, card_smWords]
  simp only [fieldCollisionCount, Nat.mul_assoc]

private theorem onCurve_collision_card {p : Profile} {limbs reps bits : Nat}
    (c : ChallengeWords p limbs reps bits) :
    (Finset.univ.filter fun x : ChallengeWords p limbs reps bits =>
      fieldChallenge x.onCurve = fieldChallenge c.onCurve).card ≤
      fieldCollisionCount p limbs reps bits := by
  classical
  have h := card_filter_le_of_injective
    (fun x : ChallengeWords p limbs reps bits =>
      fieldChallenge x.onCurve = fieldChallenge c.onCurve)
    (β := (Fin fieldFibreCeiling × FieldWord) × TransferRows limbs reps bits × SMWords p)
    (fun x => ((fieldWordQuotient x.val.onCurve, x.val.link), x.val.transfer,
      x.val.smBit, x.val.pa))
    (by
      intro x y he
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨hq, hl⟩, ht, hs, hp⟩ := he
      exact Subtype.ext (challengeWords_eq ht
        (fieldWord_eq_of_challenge_of_quotient (x.property.trans y.property.symm) hq)
        hl hs hp))
  exact h.trans_eq (card_fieldCollisionSpace p limbs reps bits)

private theorem link_collision_card {p : Profile} {limbs reps bits : Nat}
    (c : ChallengeWords p limbs reps bits) :
    (Finset.univ.filter fun x : ChallengeWords p limbs reps bits =>
      fieldChallenge x.link = fieldChallenge c.link).card ≤
      fieldCollisionCount p limbs reps bits := by
  classical
  have h := card_filter_le_of_injective
    (fun x : ChallengeWords p limbs reps bits =>
      fieldChallenge x.link = fieldChallenge c.link)
    (β := (Fin fieldFibreCeiling × FieldWord) × TransferRows limbs reps bits × SMWords p)
    (fun x => ((fieldWordQuotient x.val.link, x.val.onCurve), x.val.transfer,
      x.val.smBit, x.val.pa))
    (by
      intro x y he
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨hq, ho⟩, ht, hs, hp⟩ := he
      exact Subtype.ext (challengeWords_eq ht ho
        (fieldWord_eq_of_challenge_of_quotient (x.property.trans y.property.symm) hq) hs hp))
  exact h.trans_eq (card_fieldCollisionSpace p limbs reps bits)

private theorem transfer_collision_card {p : Profile} {limbs reps bits : Nat}
    (c : ChallengeWords p limbs reps bits) (j : Fin limbs) :
    (Finset.univ.filter fun x : ChallengeWords p limbs reps bits =>
      x.transfer j = c.transfer j).card ≤
      limbCollisionCount p limbs reps bits := by
  classical
  cases limbs with
  | zero => exact Fin.elim0 j
  | succ limbs =>
    have h := card_filter_le_of_injective
      (fun x : ChallengeWords p (limbs + 1) reps bits => x.transfer j = c.transfer j)
      (β := TransferRows limbs reps bits × FieldWord × FieldWord × SMWords p)
      (fun x => ((fun t => x.val.transfer (j.succAbove t)), x.val.onCurve, x.val.link,
        x.val.smBit, x.val.pa))
      (by
        intro x y he
        simp only [Prod.mk.injEq] at he
        obtain ⟨htr, ho, hl, hs, hp⟩ := he
        apply Subtype.ext
        refine challengeWords_eq ?_ ho hl hs hp
        funext t
        exact Fin.succAboveCases (α := fun i => x.val.transfer i = y.val.transfer i) j
          (x.property.trans y.property.symm) (congrFun htr) t)
    refine h.trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_fieldWord,
      card_transferRows, card_smWords]
    simp only [limbCollisionCount, pow_two, Nat.add_sub_cancel, Nat.mul_assoc]

/-- A round without a joint fork has either the same branch bit or the same reduced PA word. -/
theorem separatePA_noSMFork_iff {limbs reps bits : Nat}
    (c x : ChallengeWords .separatePA limbs reps bits) :
    (¬ SMFork c x) ↔ ∀ i, x.smBit i = c.smBit i ∨
      fieldChallenge (x.pa i) = fieldChallenge (c.pa i) := by
  rw [separatePA_smFork_iff]
  push Not
  constructor
  · intro hn i
    by_cases h : x.smBit i = c.smBit i
    · exact Or.inl h
    · exact Or.inr ((hn i (Ne.symm h)).symm)
  · intro hn i hb
    exact ((hn i).resolve_left (Ne.symm hb)).symm

private theorem sharedBit_sm_collision_card {limbs reps bits : Nat}
    (c : ChallengeWords .sharedBit limbs reps bits) :
    (Finset.univ.filter fun x => ¬ SMFork c x).card ≤
      smCollisionCount .sharedBit limbs reps bits := by
  classical
  have h := card_filter_le_of_injective
    (fun x : ChallengeWords .sharedBit limbs reps bits => ¬ SMFork c x)
    (β := TransferRows limbs reps bits × FieldWord × FieldWord)
    (fun x => (x.val.transfer, x.val.onCurve, x.val.link))
    (by
      intro x y he
      simp only [Prod.mk.injEq] at he
      obtain ⟨ht, ho, hl⟩ := he
      have hx : c.smBit = x.val.smBit := by simpa [sharedBit_smFork_iff] using x.property
      have hy : c.smBit = y.val.smBit := by simpa [sharedBit_smFork_iff] using y.property
      have hp : x.val.pa = y.val.pa := Subsingleton.elim (α := Unit) _ _
      exact Subtype.ext (challengeWords_eq ht ho hl (hx.symm.trans hy) hp))
  refine h.trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_prod, card_transferRows, card_fieldWord]
  simp only [smCollisionCount, smIncompatibleCount, pow_two, Nat.mul_one]

-- A bad separate-PA round has one of two encodings. With the centre's bit
-- it retains the entire PA word. With the other bit the remainder is fixed,
-- so its quotient suffices.
private def badSeparateRoundCode {limbs reps bits : Nat}
    (c x : ChallengeWords .separatePA limbs reps bits) (i : SMRound) :
    FieldWord ⊕ Fin fieldFibreCeiling :=
  if x.smBit i = c.smBit i then Sum.inl (x.pa i) else Sum.inr (fieldWordQuotient (x.pa i))

private theorem badSeparateRoundCode_eq {limbs reps bits : Nat}
    (c x y : ChallengeWords .separatePA limbs reps bits) (i : SMRound)
    (hx : ¬ SMFork c x) (hy : ¬ SMFork c y)
    (he : badSeparateRoundCode c x i = badSeparateRoundCode c y i) :
    x.smBit i = y.smBit i ∧ x.pa i = y.pa i := by
  by_cases hxb : x.smBit i = c.smBit i <;> by_cases hyb : y.smBit i = c.smBit i
  · refine ⟨hxb.trans hyb.symm, ?_⟩
    simpa [badSeparateRoundCode, hxb, hyb] using he
  · simp [badSeparateRoundCode, hxb, hyb] at he
  · simp [badSeparateRoundCode, hxb, hyb] at he
  · have hb : x.smBit i = y.smBit i := by
      cases hxc : x.smBit i <;> cases hyc : y.smBit i <;> cases hc : c.smBit i <;> simp_all
    have hxmod := (((separatePA_noSMFork_iff c x).mp hx) i).resolve_left hxb
    have hymod := (((separatePA_noSMFork_iff c y).mp hy) i).resolve_left hyb
    refine ⟨hb, fieldWord_eq_of_challenge_of_quotient (hxmod.trans hymod.symm) ?_⟩
    simpa [badSeparateRoundCode, hxb, hyb] using he

private theorem card_separateBadRounds :
    Fintype.card (SMRound → FieldWord ⊕ Fin fieldFibreCeiling) =
      (fieldWordCount + fieldFibreCeiling) ^ 128 := by
  have hr : Fintype.card (FieldWord ⊕ Fin fieldFibreCeiling) =
      fieldWordCount + fieldFibreCeiling := by
    rw [Fintype.card_sum, card_fieldWord, card_fieldQuotient]
  rw [Fintype.card_pi_const, hr]

private theorem card_separateSMCollisionSpace (limbs reps bits : Nat) :
    Fintype.card (TransferRows limbs reps bits × FieldWord × FieldWord ×
      (SMRound → FieldWord ⊕ Fin fieldFibreCeiling)) =
      smCollisionCount .separatePA limbs reps bits := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_transferRows,
    card_fieldWord, card_separateBadRounds]
  simp only [smCollisionCount, smIncompatibleCount, pow_two, Nat.mul_assoc]

private theorem separatePA_sm_collision_card {limbs reps bits : Nat}
    (c : ChallengeWords .separatePA limbs reps bits) :
    (Finset.univ.filter fun x => ¬ SMFork c x).card ≤
      smCollisionCount .separatePA limbs reps bits := by
  classical
  have h := card_filter_le_of_injective
    (fun x : ChallengeWords .separatePA limbs reps bits => ¬ SMFork c x)
    (β := TransferRows limbs reps bits × FieldWord × FieldWord ×
      (SMRound → FieldWord ⊕ Fin fieldFibreCeiling))
    (fun x => (x.val.transfer, x.val.onCurve, x.val.link, badSeparateRoundCode c x.val))
    (by
      intro x y he
      simp only [Prod.mk.injEq] at he
      obtain ⟨ht, ho, hl, hs⟩ := he
      have heq i := badSeparateRoundCode_eq c x.val y.val i x.property y.property (congrFun hs i)
      exact Subtype.ext (challengeWords_eq ht ho hl
        (funext fun i => (heq i).1) (funext fun i => (heq i).2)))
  exact h.trans_eq (card_separateSMCollisionSpace limbs reps bits)

private theorem sm_collision_card {p : Profile} {limbs reps bits : Nat}
    (c : ChallengeWords p limbs reps bits) :
    (Finset.univ.filter fun x => ¬ SMFork c x).card ≤ smCollisionCount p limbs reps bits := by
  classical
  cases p
  · exact sharedBit_sm_collision_card c
  · exact separatePA_sm_collision_card c

/-- The union bound for incompatible device challenges, including the centre.
The terms count collisions on the two field challenges, the complete
repetition row of any limb, and failure to fork any one SM round. -/
def incompatibleChallengeCount (p : Profile) (limbs reps bits : Nat) : Nat :=
  2 * fieldCollisionCount p limbs reps bits +
    limbs * limbCollisionCount p limbs reps bits + smCollisionCount p limbs reps bits

theorem incompatible_challenge_count_le {p : Profile} {limbs reps bits : Nat}
    (c : ChallengeWords p limbs reps bits) :
    (Finset.univ.filter fun x => ¬ Compatible c x).card ≤
      incompatibleChallengeCount p limbs reps bits := by
  classical
  let oc := Finset.univ.filter (fun x : ChallengeWords p limbs reps bits =>
    fieldChallenge x.onCurve = fieldChallenge c.onCurve)
  let lk := Finset.univ.filter (fun x : ChallengeWords p limbs reps bits =>
    fieldChallenge x.link = fieldChallenge c.link)
  let tr := (Finset.univ : Finset (Fin limbs)).biUnion fun j =>
    Finset.univ.filter (fun x : ChallengeWords p limbs reps bits => x.transfer j = c.transfer j)
  let sm := Finset.univ.filter (fun x => ¬ SMFork c x)
  have hc : (Finset.univ.filter fun x => ¬ Compatible c x) ⊆ oc ∪ (lk ∪ (tr ∪ sm)) := by
    intro x hx
    have hn := (Finset.mem_filter.mp hx).2
    by_cases h₁ : fieldChallenge x.onCurve = fieldChallenge c.onCurve
    · exact Finset.mem_union_left _ (by simp [oc, h₁])
    refine Finset.mem_union_right _ ?_
    by_cases h₂ : fieldChallenge x.link = fieldChallenge c.link
    · exact Finset.mem_union_left _ (by simp [lk, h₂])
    refine Finset.mem_union_right _ ?_
    by_cases ht : TransferForks c x
    · have hsm : ¬ SMFork c x := fun h => hn ⟨Ne.symm h₁, Ne.symm h₂, ht, h⟩
      exact Finset.mem_union_right _ (by simp [sm, hsm])
    · obtain ⟨j, hj⟩ := not_forall.mp ht
      have hrow : x.transfer j = c.transfer j := by
        funext t
        by_contra h
        exact hj ⟨t, Ne.symm h⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, by simp, by simp [hrow]⟩)
  have htr : tr.card ≤ limbs * limbCollisionCount p limbs reps bits := by
    calc
      _ ≤ ∑ j : Fin limbs, (Finset.univ.filter fun x : ChallengeWords p limbs reps bits =>
          x.transfer j = c.transfer j).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin limbs, limbCollisionCount p limbs reps bits :=
        Finset.sum_le_sum fun j _ => transfer_collision_card c j
      _ = _ := by simp
  have hsum : (oc ∪ (lk ∪ (tr ∪ sm))).card ≤
      oc.card + (lk.card + (tr.card + sm.card)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le tr sm) lk.card)) oc.card)
  refine (Finset.card_le_card hc).trans (hsum.trans ?_)
  simpa only [incompatibleChallengeCount, Nat.two_mul, Nat.add_assoc] using
    Nat.add_le_add (onCurve_collision_card c) (Nat.add_le_add (link_collision_card c)
      (Nat.add_le_add htr (sm_collision_card c)))

/-- The binding digest is retained as a separate coordinate of a tuple answer. -/
abbrev BindingDigest := Fin (2 ^ 256)

theorem incompatible_tuple_count_le {Root : Type} [Fintype Root]
    {p : Profile} {limbs reps bits : Nat} (c : ChallengeWords p limbs reps bits) :
    (Finset.univ.filter fun x : Root × ChallengeWords p limbs reps bits =>
      ¬ Compatible c x.2).card ≤ Fintype.card Root * incompatibleChallengeCount p limbs reps bits := by
  classical
  let e : { x : Root × ChallengeWords p limbs reps bits // ¬ Compatible c x.2 } ≃
      Root × { x : ChallengeWords p limbs reps bits // ¬ Compatible c x } :=
    { toFun := fun x => (x.val.1, ⟨x.val.2, x.property⟩)
      invFun := fun x => ⟨(x.1, x.2.val), x.2.property⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype]
  exact Nat.mul_le_mul_left _ (incompatible_challenge_count_le c)

end DeviceBinding
