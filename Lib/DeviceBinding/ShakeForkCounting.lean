-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkReplay
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-! Finite-table counting for the physical replay that changes only the
originally selected address. All other answers and the common tape are fixed.
The accepting replay must select the original address again. -/
namespace DeviceBinding.SharedShaReplay.ShakeFork.Counting

variable {Key Word : Type} [Fintype Key] [Fintype Word] [DecidableEq Key] [DecidableEq Word]
abbrev Table (K W : Type) := K → W

/-- Identify a coordinate line by the selected key and by the table with
that one word reset to a fixed value. -/
def line (zero : Word) (pick : Table Key Word → Key) (c : Table Key Word) :=
  (pick c, Function.update c (pick c) zero)

def alternatives (acc : Finset (Table Key Word)) (pick : Table Key Word → Key) (c : Table Key Word) :=
  Finset.univ.filter fun w =>
    w ≠ c (pick c) ∧ Function.update c (pick c) w ∈ acc ∧ pick (Function.update c (pick c) w) = pick c

omit [Fintype Key] [Fintype Word] [DecidableEq Word] in
private theorem line_eq_iff (zero : Word) (pick : Table Key Word → Key) (c b : Table Key Word) :
    line zero pick b = line zero pick c ↔
      pick b = pick c ∧ Function.update c (pick c) (b (pick c)) = b := by
  constructor
  · intro h
    obtain ⟨hk, ht⟩ := Prod.mk.inj h
    refine ⟨hk, ?_⟩
    change Function.update b (pick b) zero = Function.update c (pick c) zero at ht
    rw [hk] at ht
    ext j
    by_cases hj : j = pick c
    · simp [hj]
    · simpa [hj] using (congrFun ht j).symm
  · rintro ⟨hk, hb⟩
    unfold line
    rw [hk, ← hb]
    -- Keep the selected key fixed on the right before resetting the word.
    simp

private theorem alternatives_card (zero : Word) (acc : Finset (Table Key Word))
    (pick : Table Key Word → Key) (c : Table Key Word) (hc : c ∈ acc) :
    (alternatives acc pick c).card + 1 =
      (acc.filter fun b => line zero pick b = line zero pick c).card := by
  classical
  let fiber := acc.filter fun b => line zero pick b = line zero pick c
  have self : c ∈ fiber := Finset.mem_filter.mpr ⟨hc, rfl⟩
  have eq : (alternatives acc pick c).card = (fiber.erase c).card := by
    apply Finset.card_bij (fun w _ => Function.update c (pick c) w)
    · intro w hw
      obtain ⟨ne, mem, key⟩ := (Finset.mem_filter.mp hw).2
      apply Finset.mem_erase.mpr
      refine ⟨fun h => ne (by simpa using congrFun h (pick c)), Finset.mem_filter.mpr ⟨mem, ?_⟩⟩
      exact (line_eq_iff zero pick ..).mpr ⟨key, by simp⟩
    · intro w _ u _ h
      simpa using congrFun h (pick c)
    · intro b hb
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hb
      obtain ⟨inAcc, same⟩ := Finset.mem_filter.mp mem
      obtain ⟨key, back⟩ := (line_eq_iff zero pick c b).mp same
      refine ⟨b (pick c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, back⟩
      refine ⟨?_, by rwa [back], by rwa [back]⟩
      intro h
      apply ne
      rw [h] at back
      simpa using back.symm
  rw [eq, Finset.card_erase_add_one self]

/-- Exact first and second counts for the one-word replacement experiment.
Counting every accepting table with its unchanged choice as well gives the
second moment of the number of good words on each coordinate line. -/
theorem oneWord_count (zero : Word) (acc : Finset (Table Key Word)) (pick : Table Key Word → Key) :
    acc.card ^ 2 ≤ (acc.image (line zero pick)).card *
      ((∑ c ∈ acc, (alternatives acc pick c).card) + acc.card) := by
  classical
  let f := line zero pick
  let lines := acc.image f
  let count := fun t => (acc.filter fun c => f c = t).card
  have maps (c : Table Key Word) (hc : c ∈ acc) : f c ∈ lines := Finset.mem_image_of_mem f hc
  have count1 : acc.card = ∑ t ∈ lines, count t := Finset.card_eq_sum_card_fiberwise maps
  have count2 : (∑ t ∈ lines, count t ^ 2) = (∑ c ∈ acc, (alternatives acc pick c).card) + acc.card := by
    calc
      _ = ∑ t ∈ lines, ∑ _c ∈ acc.filter (fun c => f c = t), count t := by simp [count, sq]
      _ = ∑ c ∈ acc, count (f c) := Finset.sum_fiberwise_of_maps_to' maps count
      _ = ∑ c ∈ acc, ((alternatives acc pick c).card + 1) :=
        Finset.sum_congr rfl fun c hc => (alternatives_card zero acc pick c hc).symm
      _ = _ := by simp [Finset.sum_add_distrib]
  calc
    acc.card ^ 2 = (∑ t ∈ lines, count t) ^ 2 := congrArg (· ^ 2) count1
    _ ≤ lines.card * ∑ t ∈ lines, count t ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := Nat) lines (fun _ => 1) count
    _ = _ := by rw [count2]

/-- The selected address was queried on an accepting run. Visiting an
address is decided before its answer, so changing only that answer cannot
remove the visit. Each execution visits at most q distinct addresses. -/
theorem oneWord_queryBound (zero : Word) (acc : Finset (Table Key Word)) (pick : Table Key Word → Key)
    (visits : Table Key Word → Finset Key) (q : Nat)
    (selected : ∀ c ∈ acc, pick c ∈ visits c)
    (reached : ∀ c k, k ∈ visits c → ∀ w, k ∈ visits (Function.update c k w))
    (budget : ∀ c, (visits c).card ≤ q) :
    Fintype.card Word * acc.card ^ 2 ≤
      (Fintype.card (Table Key Word) * q) * ((∑ c ∈ acc, (alternatives acc pick c).card) + acc.card) := by
  classical
  let lines := acc.image (line zero pick)
  let pairs := lines ×ˢ (Finset.univ : Finset Word)
  let traces := (Finset.univ : Finset (Table Key Word)).sigma visits
  let openAt : ((Key × Table Key Word) × Word) → Σ _ : Table Key Word, Key :=
    fun ((k, c), w) => ⟨Function.update c k w, k⟩
  let closeAt : (Σ _ : Table Key Word, Key) → ((Key × Table Key Word) × Word) :=
    fun ⟨c, k⟩ => ((k, Function.update c k zero), c k)
  have size : pairs.card ≤ traces.card := by
    apply Finset.card_le_card_of_injOn openAt
    · rintro ⟨⟨k, a⟩, w⟩ hw
      obtain ⟨c, hc, eq⟩ := Finset.mem_image.mp (Finset.mem_product.mp hw).1
      cases eq
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [openAt, line] using reached c (pick c) (selected c hc) w
    · have invert (x) (hx : x ∈ pairs) : closeAt (openAt x) = x := by
        rcases x with ⟨⟨k, a⟩, w⟩
        obtain ⟨c, hc, eq⟩ := Finset.mem_image.mp (Finset.mem_product.mp hx).1
        cases eq
        simp [openAt, closeAt]
      intro x hx y hy eq
      exact (invert x hx).symm.trans ((congrArg closeAt eq).trans (invert y hy))
  have lineBudget : Fintype.card Word * lines.card ≤ Fintype.card (Table Key Word) * q := by
    calc
      _ = pairs.card := by simp [pairs, Nat.mul_comm]
      _ ≤ traces.card := size
      _ = ∑ c : Table Key Word, (visits c).card := Finset.card_sigma ..
      _ ≤ ∑ _c : Table Key Word, q := Finset.sum_le_sum fun c _ => budget c
      _ = _ := by simp
  calc
    _ ≤ Fintype.card Word * (lines.card *
        ((∑ c ∈ acc, (alternatives acc pick c).card) + acc.card)) :=
      Nat.mul_le_mul_left _ (oneWord_count zero acc pick)
    _ = _ * _ := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ lineBudget

open OracleComp OracleSpec

/-- Distinct addresses visited in one deterministic execution on a fixed table. -/
def visitSet {A : Type} (P : OracleComp (Key →ₒ Word) A) (c : Table Key Word) : Finset Key :=
  OracleComp.recOn (motive := fun _ => Finset Key) P (fun _ => ∅)
    fun k _ next => insert k (next (c k))

omit [Fintype Key] [Fintype Word] [DecidableEq Word] in
theorem visitSet_reached {A : Type} (P : OracleComp (Key →ₒ Word) A) (c : Table Key Word)
    (k : Key) (w : Word) (hit : k ∈ visitSet P c) :
    k ∈ visitSet P (Function.update c k w) := by
  induction P using OracleComp.inductionOn with
  | pure _ => exact (Finset.notMem_empty _ hit).elim
  | query_bind j next ih =>
    change k ∈ insert j (visitSet (next (c j)) c) at hit
    change k ∈ insert j (visitSet (next ((Function.update c k w) j)) _)
    by_cases h : k = j
    · exact Finset.mem_insert.mpr (Or.inl h)
    · rw [Function.update_of_ne (Ne.symm h)]
      exact Finset.mem_insert_of_mem (ih _ ((Finset.mem_insert.mp hit).resolve_left h))

omit [Fintype Key] [Fintype Word] [DecidableEq Word] in
theorem visitSet_budget {A : Type} (P : OracleComp (Key →ₒ Word) A) (c : Table Key Word)
    (q : Nat) (budget : IsQueryBoundP P (fun _ => True) q) : (visitSet P c).card ≤ q := by
  induction P using OracleComp.inductionOn generalizing q with
  | pure _ => exact Nat.zero_le _
  | query_bind k next ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    have pos : 0 < q := budget.1.resolve_left (by simp)
    change (insert k (visitSet (next (c k)) c)).card ≤ q
    have bound := ih (c k) (q-1) (budget.2 (c k))
    have step := Finset.card_insert_le k (visitSet (next (c k)) c)
    omega

/-- With uniform tables and an independent uniform replacement word, writing
ε for original acceptance and η for a changed accepting replay selecting the
same address, the count below is ε² ≤ q (η + ε / |Word|). The query program
may select addresses adaptively. No independence of acceptance is required. -/
theorem oneWord_program {A : Type} (P : OracleComp (Key →ₒ Word) A) (q : Nat)
    (budget : IsQueryBoundP P (fun _ => True) q) (zero : Word)
    (acc : Finset (Table Key Word)) (pick : Table Key Word → Key)
    (selected : ∀ c ∈ acc, pick c ∈ visitSet P c) :
    Fintype.card Word * acc.card ^ 2 ≤
      (Fintype.card (Table Key Word) * q) * ((∑ c ∈ acc, (alternatives acc pick c).card) + acc.card) :=
  oneWord_queryBound zero acc pick (visitSet P) q selected
    (fun c k hit w => visitSet_reached P c k w hit) (fun c => visitSet_budget P c q budget)

end DeviceBinding.SharedShaReplay.ShakeFork.Counting
