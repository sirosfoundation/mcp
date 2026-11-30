-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree1.Alg

/-!
# P4.2 (XT₁) The greedy selection of compatible siblings

`greedySel compat x₀ r [] l` keeps a value of `l` when it is compatible with the centre `x₀` and
with every value kept before, until `r` are kept.
* `greedySel_valid`: every kept value is compatible with `x₀` and with every value kept before it;
* `greedySel_length_eq`: with at most `ell` values incompatible with any centre (itself included),
  `r·ell` distinct values different from `x₀` give `r` kept values. A rejected value is
  incompatible with `x₀` (at most `ell − 1` such values besides `x₀`) or with a kept value (at most
  `ell` each, itself included), so fewer than `r` kept values leave at most `r·ell − 1` values.
-/

namespace Socket

variable {Chal α : Type} (compat : Chal → Chal → Bool) (x₀ : Chal) (r : ℕ)

theorem greedySel_prefix : ∀ (kept l : List (Chal × α)),
    ∃ s, greedySel compat x₀ r kept l = kept ++ s ∧ s.Sublist l
  | kept, [] => ⟨[], by simp [greedySel]⟩
  | kept, y :: ys => by
      unfold greedySel
      split_ifs
      · obtain ⟨s, hs, hsub⟩ := greedySel_prefix (kept ++ [y]) ys
        exact ⟨y :: s, by rw [hs]; simp, hsub.cons_cons y⟩
      · obtain ⟨s, hs, hsub⟩ := greedySel_prefix kept ys
        exact ⟨s, hs, hsub.cons y⟩

theorem greedySel_length_le : ∀ (kept l : List (Chal × α)), kept.length ≤ r →
    (greedySel compat x₀ r kept l).length ≤ r
  | kept, [], h => by simpa [greedySel] using h
  | kept, y :: ys, h => by
      unfold greedySel
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact greedySel_length_le (kept ++ [y]) ys (by simp; omega)
      · exact greedySel_length_le kept ys h

theorem greedySel_kept_sub : ∀ (kept l : List (Chal × α)), ∀ z ∈ kept,
    z ∈ greedySel compat x₀ r kept l := by
  intro kept l z hz
  obtain ⟨s, hs, -⟩ := greedySel_prefix compat x₀ r kept l
  rw [hs]
  exact List.mem_append_left _ hz

/-- A value of `l` that was not kept is incompatible with `x₀` or with a kept value. -/
theorem greedySel_rejected (hself : ∀ c, compat c c = false) : ∀ (kept l : List (Chal × α)),
    (greedySel compat x₀ r kept l).length < r → ∀ y ∈ l,
      compat x₀ y.1 = false ∨ ∃ z ∈ greedySel compat x₀ r kept l, compat z.1 y.1 = false
  | kept, [], _, y, hy => by simp at hy
  | kept, y :: ys, hlt, y', hy' => by
      unfold greedySel at hlt ⊢
      split_ifs at hlt ⊢ with hc
      · rcases List.mem_cons.mp hy' with rfl | hy'
        · exact Or.inr ⟨y', greedySel_kept_sub compat x₀ r _ ys y' (by simp), hself _⟩
        · exact greedySel_rejected hself (kept ++ [y]) ys hlt y' hy'
      · rcases List.mem_cons.mp hy' with rfl | hy'
        · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, List.all_eq_true,
            not_forall, Bool.not_eq_true] at hc
          have hk : kept.length < r := by
            have := greedySel_length_le compat x₀ r kept ys
            obtain ⟨s, hs, -⟩ := greedySel_prefix compat x₀ r kept ys
            have h2 : kept.length ≤ (greedySel compat x₀ r kept ys).length := by rw [hs]; simp
            omega
          by_cases h0 : compat x₀ y'.1 = true
          · obtain ⟨z, hz, hzf⟩ := hc ⟨hk, h0⟩
            exact Or.inr ⟨z, greedySel_kept_sub compat x₀ r kept ys z hz, hzf⟩
          · exact Or.inl (by simpa using h0)
        · exact greedySel_rejected hself kept ys hlt y' hy'

/-- **Validity**: kept values are compatible with `x₀` and with every value kept before. -/
theorem greedySel_valid : ∀ (kept l : List (Chal × α)), (∀ y ∈ kept, compat x₀ y.1 = true) →
    kept.Pairwise (fun z y => compat z.1 y.1 = true) →
    (∀ y ∈ greedySel compat x₀ r kept l, compat x₀ y.1 = true) ∧
      (greedySel compat x₀ r kept l).Pairwise (fun z y => compat z.1 y.1 = true)
  | kept, [], h1, h2 => by unfold greedySel; exact ⟨h1, h2⟩
  | kept, y :: ys, h1, h2 => by
      unfold greedySel
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        refine greedySel_valid (kept ++ [y]) ys (fun z hz => ?_) ?_
        · rcases List.mem_append.mp hz with hz | hz
          · exact h1 z hz
          · simp only [List.mem_singleton] at hz; subst hz; exact hc.1.2
        · rw [List.pairwise_append]
          exact ⟨h2, List.pairwise_singleton _ _, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; exact hc.2 a ha⟩
      · exact greedySel_valid kept ys h1 h2

variable [DecidableEq Chal] [Fintype Chal]

/-- **Enough distinct values give `r` kept values.** -/
theorem greedySel_length_eq (ell : ℕ) (hself : ∀ c, compat c c = false)
    (hcard : ∀ c, (Finset.univ.filter fun x => compat c x = false).card ≤ ell)
    (l : List (Chal × α)) (hnd : (l.map Prod.fst).Nodup) (hne : ∀ y ∈ l, y.1 ≠ x₀)
    (hl : r * ell ≤ l.length) : (greedySel compat x₀ r [] l).length = r := by
  have hle := greedySel_length_le compat x₀ r [] l (by simp)
  by_contra hne'
  have hlt : (greedySel compat x₀ r [] l).length < r := lt_of_le_of_ne hle hne'
  set sel := greedySel compat x₀ r [] l
  have hrej := greedySel_rejected compat x₀ r hself [] l hlt
  -- every value of `l` lies in the incompatible sets of `x₀` (without `x₀`) and of the kept ones
  let B : Finset Chal := ((Finset.univ.filter fun x => compat x₀ x = false).erase x₀) ∪
    (sel.map Prod.fst).toFinset.biUnion fun z => Finset.univ.filter fun x => compat z x = false
  have hsub : (l.map Prod.fst).toFinset ⊆ B := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rcases hrej y hy with h | ⟨z, hz, h⟩
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne y hy, by simp [h]⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z.1, ?_, by simp [h]⟩)
      simp only [List.mem_toFinset, List.mem_map]
      exact ⟨z, hz, rfl⟩
  have hB : B.card ≤ (ell - 1) + (r - 1) * ell := by
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [Finset.card_erase_of_mem (by simp [hself])]
      exact Nat.sub_le_sub_right (hcard x₀) 1
    · refine Finset.card_biUnion_le.trans ?_
      calc _ ≤ ∑ _z ∈ (sel.map Prod.fst).toFinset, ell := Finset.sum_le_sum fun z _ => hcard z
        _ = (sel.map Prod.fst).toFinset.card * ell := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (r - 1) * ell := by
            gcongr
            exact (List.toFinset_card_le _).trans (by simp; omega)
  have hlen : l.length ≤ B.card := by
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnd, List.length_map] at this
  have hell : 1 ≤ ell := by
    have h1 := hcard x₀
    have h2 : x₀ ∈ Finset.univ.filter fun x => compat x₀ x = false := by simp [hself]
    have := Finset.card_pos.mpr ⟨x₀, h2⟩
    omega
  have : (ell - 1) + (r - 1) * ell < r * ell := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp at hlt
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp only [Nat.add_sub_cancel, add_mul, one_mul]
      omega
  omega

end Socket
