/-
Copyright (c) 2026 The SIROS Foundation
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pseudonym observations after discrete logarithms

The polynomial profile uses the rank and fiber lemmas here through `Pseudonym.PolynomialThreshold`.
The independent-row probabilities describe the earlier indexed-base construction.

That scalar model starts with logged pseudonyms and bases whose discrete logarithms to
one generator are known. An observation is a row of base logarithms and its dot product
with the seed. A fresh ideal row is uniform on the full product of field elements, so
its coordinates are independent. The indexed-base profile admits only rows with nonzero coordinates
and nonzero true pseudonym logarithm, and only seeds with nonzero coordinates.

The probability results fix the two seeds before drawing the fresh row. Conditioning
models rejection from ideal uniform draws. The model assumes access to discrete logs
and does not analyze their cost, concrete hash-to-curve sampling, or other transcript data.
-/

namespace Pseudonym

open Matrix

variable {F : Type*} [Field F] {k t : ℕ}

section Observations

/-- The discrete-log observations for a collection of scopes. -/
abbrev observations (A : Matrix (Fin t) (Fin k) F) : (Fin k → F) →ₗ[F] (Fin t → F) :=
  A.mulVecLin

/-- The set of seeds that fit one transcript of scalar observations. -/
abbrev SeedFiber (A : Matrix (Fin t) (Fin k) F) (y : Fin t → F) :=
  {m : Fin k → F // observations A m = y}

/-- A nonempty linear fiber is a translate of the kernel by any one solution. -/
private def fiberEquivKer {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) {y : W} (x₀ : V) (hx₀ : f x₀ = y) :
    {x : V // f x = y} ≃ LinearMap.ker f where
  toFun x := ⟨x - x₀, LinearMap.mem_ker.mpr (by rw [map_sub, x.property, hx₀, sub_self])⟩
  invFun v := ⟨v + x₀, by rw [map_add, LinearMap.mem_ker.mp v.property, zero_add, hx₀]⟩
  left_inv x := Subtype.ext (sub_add_cancel (↑x : V) x₀)
  right_inv v := Subtype.ext (add_sub_cancel_right (↑v : V) x₀)

/-- Coordinates for a consistent affine solution space, translating by any known solution. -/
def seedFiberEquivKernel (A : Matrix (Fin t) (Fin k) F) {y : Fin t → F}
    (m₀ : Fin k → F) (hm₀ : observations A m₀ = y) :
    SeedFiber A y ≃ LinearMap.ker (observations A) :=
  fiberEquivKer (observations A) m₀ hm₀

/-- The affine solution space has dimension `k - rank A` when it is nonempty. -/
theorem observationKernel_finrank (A : Matrix (Fin t) (Fin k) F) :
    Module.finrank F (LinearMap.ker (observations A)) = k - A.rank := by
  have h := (observations A).finrank_range_add_finrank_ker
  change A.rank + Module.finrank F (LinearMap.ker (observations A)) =
    Module.finrank F (Fin k → F) at h
  rw [Module.finrank_pi, Fintype.card_fin] at h
  omega

/-- Every consistent transcript of rank `s` has exactly `|F|^(k-s)` full-field seeds. -/
theorem seedFiber_card [Fintype F] (A : Matrix (Fin t) (Fin k) F) {y : Fin t → F}
    (m₀ : Fin k → F) (hm₀ : observations A m₀ = y) :
    Nat.card (SeedFiber A y) = Fintype.card F ^ (k - A.rank) := by
  rw [Nat.card_congr (seedFiberEquivKernel A m₀ hm₀),
    Module.natCard_eq_pow_finrank (K := F), observationKernel_finrank,
    Nat.card_eq_fintype_card]

/-- Fewer than `k` independent equations leave a second full-field solution. -/
theorem exists_other_seed_of_rank_lt (A : Matrix (Fin t) (Fin k) F) (hrank : A.rank < k)
    (m : Fin k → F) : ∃ m' : Fin k → F, m' ≠ m ∧ observations A m' = observations A m := by
  have hker : LinearMap.ker (observations A) ≠ ⊥ := by
    apply Submodule.one_le_finrank_iff.mp
    rw [observationKernel_finrank]
    omega
  obtain ⟨v, hv, hv₀⟩ : ∃ v ∈ LinearMap.ker (observations A), v ≠ 0 := by
    by_contra! h
    exact hker ((Submodule.eq_bot_iff _).mpr h)
  refine ⟨v + m, ?_, ?_⟩
  · intro hm
    exact hv₀ (add_right_cancel (hm.trans (zero_add m).symm))
  · rw [map_add, LinearMap.mem_ker.mp hv, zero_add]

/-- Full column rank determines at most one seed, independently of any sampling model. -/
theorem observations_injective_of_rank_eq (A : Matrix (Fin t) (Fin k) F) (hrank : A.rank = k) :
    Function.Injective (observations A) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  rw [observationKernel_finrank, hrank, Nat.sub_self]

/-- Any `k` observations of full rank have one candidate for every right-hand side. -/
theorem existsUnique_seed_of_square_full_rank (A : Matrix (Fin k) (Fin k) F)
    (hrank : A.rank = k) (y : Fin k → F) : ∃! m : Fin k → F, observations A m = y := by
  have hsurj : Function.Surjective (observations A) :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hrank)
  obtain ⟨m, hm⟩ := hsurj y
  exact ⟨m, hm, fun m' hm' => observations_injective_of_rank_eq A hrank (hm'.trans hm.symm)⟩

end Observations

section UniformRow

private abbrev rowMap (d : Fin k → F) : (Fin k → F) →ₗ[F] F :=
  dotProductBilin F F d

private theorem rowMap_surjective {d : Fin k → F} (hd : d ≠ 0) :
    Function.Surjective (rowMap d) := by
  have hcoord : ∃ i : Fin k, d i ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  obtain ⟨i, hi⟩ := hcoord
  intro a
  refine ⟨Pi.single i (a / d i), ?_⟩
  change d ⬝ᵥ Pi.single i (a / d i) = a
  rw [dotProduct_single, mul_comm, div_mul_cancel₀ _ hi]

private theorem rowKernel_finrank {d : Fin k → F} (hd : d ≠ 0) :
    Module.finrank F (LinearMap.ker (rowMap d)) = k - 1 := by
  have h := (rowMap d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (rowMap_surjective hd), finrank_top,
    Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at h
  omega

/-- Every value of the dot product with a fixed nonzero seed difference has `|F|^(k-1)` rows. -/
theorem dotProduct_fiber_card [Fintype F] {d : Fin k → F} (hd : d ≠ 0) (a : F) :
    Nat.card {row : Fin k → F // row ⬝ᵥ d = a} = Fintype.card F ^ (k - 1) := by
  obtain ⟨row₀, hrow₀⟩ := rowMap_surjective hd a
  have e : {row : Fin k → F // row ⬝ᵥ d = a} ≃ LinearMap.ker (rowMap d) :=
    (Equiv.subtypeEquivRight (fun row => by
      change row ⬝ᵥ d = a ↔ d ⬝ᵥ row = a
      rw [dotProduct_comm row d])).trans (fiberEquivKer (rowMap d) row₀ hrow₀)
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := F), rowKernel_finrank hd,
    Nat.card_eq_fintype_card]

/-- Rows on which a fixed false candidate and the true seed give the same log. -/
theorem false_grouping_row_card [Fintype F] {candidate truth : Fin k → F}
    (hne : candidate ≠ truth) :
    Nat.card {row : Fin k → F // row ⬝ᵥ candidate = row ⬝ᵥ truth} =
      Fintype.card F ^ (k - 1) := by
  have e : {row : Fin k → F // row ⬝ᵥ candidate = row ⬝ᵥ truth} ≃
      {row : Fin k → F // row ⬝ᵥ (candidate - truth) = 0} :=
    Equiv.subtypeEquivRight (fun row => by rw [dotProduct_sub, sub_eq_zero])
  exact (Nat.card_congr e).trans (dotProduct_fiber_card (sub_ne_zero.mpr hne) 0)

end UniformRow

section FiniteProbability

variable {Ω : Type*}

/-- Probability of an event under uniform sampling from a nonempty finite support. -/
noncomputable def uniformOnProbability (support : Finset Ω) (event : Ω → Prop) : ℚ := by
  classical
  exact ((support.filter event).card : ℚ) / support.card

/-- Probability of an event under uniform sampling on a finite sample space. -/
noncomputable def uniformProbability [Fintype Ω] (event : Ω → Prop) : ℚ :=
  uniformOnProbability Finset.univ event

private theorem uniformProbability_eq_card [Fintype Ω] (event : Ω → Prop) :
    uniformProbability event = (Nat.card {ω : Ω // event ω} : ℚ) / Fintype.card Ω := by
  classical
  unfold uniformProbability uniformOnProbability
  rw [Finset.card_univ, Nat.subtype_card (Finset.univ.filter event) (by simp)]

/-- Conditioning a uniform distribution on a nonempty support changes any event's probability
by at most the rejected fraction. The event consisting of the support attains the bound. -/
theorem uniformOn_event_distance [Fintype Ω] (support : Finset Ω) (hs : support.Nonempty) :
    (∀ event, |uniformOnProbability support event - uniformProbability event| ≤
      1 - (support.card : ℚ) / Fintype.card Ω) ∧
    |uniformOnProbability support (· ∈ support) - uniformProbability (· ∈ support)| =
      1 - (support.card : ℚ) / Fintype.card Ω := by
  classical
  have : Nonempty Ω := ⟨hs.choose⟩
  let n : ℚ := Fintype.card Ω
  let a : ℚ := support.card
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos (α := Ω)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast Finset.card_pos.mpr hs
  have han : a ≤ n := by
    dsimp [a, n]
    exact_mod_cast support.card_le_univ
  have hratio : a / n ≤ 1 := (div_le_one hn).2 han
  constructor
  · intro event
    let x : ℚ := (support.filter event).card
    let z : ℚ := (supportᶜ.filter event).card
    have hx : x ≤ a := by
      dsimp [x, a]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset event support)
    have hz : z ≤ n - a := by
      have hc : (supportᶜ.filter event).card ≤ (supportᶜ).card :=
        Finset.card_le_card (Finset.filter_subset event supportᶜ)
      have he := (Finset.card_add_card_compl support)
      have hc' : z ≤ ((supportᶜ).card : ℚ) := by
        dsimp [z]
        exact_mod_cast hc
      have he' : a + ((supportᶜ).card : ℚ) = n := by
        dsimp [a, n]
        exact_mod_cast he
      linarith
    have hsplit : (Finset.univ.filter event).card =
        (support.filter event).card + (supportᶜ.filter event).card := by
      have hunion : Finset.univ.filter event = support.filter event ∪ supportᶜ.filter event := by
        ext ω
        by_cases h : ω ∈ support <;> simp [h]
      rw [hunion, Finset.card_union_of_disjoint]
      exact Finset.disjoint_left.mpr fun ω h₁ h₂ =>
        (Finset.mem_compl.mp (Finset.mem_filter.mp h₂).1) (Finset.mem_filter.mp h₁).1
    unfold uniformProbability uniformOnProbability
    rw [Finset.card_univ, hsplit, Nat.cast_add]
    change |x / a - (x + z) / n| ≤ 1 - a / n
    have hdecomp : x / a - (x + z) / n = x / a * (1 - a / n) - z / n := by
      field_simp
      ring
    have hx₀ : 0 ≤ x / a := div_nonneg (by positivity) ha.le
    have hx₁ : x / a ≤ 1 := (div_le_one ha).2 hx
    have hz₀ : 0 ≤ z / n := div_nonneg (by positivity) hn.le
    have hz₁ : z / n ≤ 1 - a / n := by
      calc
        z / n ≤ (n - a) / n := by gcongr
        _ = 1 - a / n := by rw [sub_div, div_self hn.ne']
    have hproduct₀ := mul_nonneg hx₀ (sub_nonneg.mpr hratio)
    have hproduct₁ := mul_le_mul_of_nonneg_right hx₁ (sub_nonneg.mpr hratio)
    rw [hdecomp, abs_le]
    constructor <;> linarith
  · have hfilter : @Finset.filter Ω (· ∈ support) (Classical.decPred _) support = support := by
      ext ω
      simp
    have huniv : @Finset.filter Ω (· ∈ support) (Classical.decPred _) Finset.univ = support := by
      ext ω
      simp
    unfold uniformProbability uniformOnProbability
    rw [hfilter, huniv, Finset.card_univ]
    change |a / a - a / n| = 1 - a / n
    rw [div_self ha.ne', abs_of_nonneg (sub_nonneg.mpr hratio)]

end FiniteProbability

section RankAndNext

variable [Fintype F]

private theorem rank_eq_row_count_iff (A : Matrix (Fin t) (Fin k) F) :
    A.rank = t ↔ LinearIndependent F A.row := by
  rw [A.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
    Set.finrank, eq_comm]

private theorem pow_sub_div_pow {q : ℚ} (hq : q ≠ 0) (htk : t ≤ k) :
    q ^ (k - t) / q ^ k = 1 / q ^ t := by
  have hpow := congrArg (fun e : ℕ => q ^ e) (Nat.sub_add_cancel htk)
  rw [pow_add] at hpow
  rw [← hpow]
  field_simp

/-- The probability of full row rank for a matrix of independent full-field coefficients. -/
theorem ideal_full_row_rank_probability (htk : t ≤ k) :
    uniformProbability (fun A : Matrix (Fin t) (Fin k) F => A.rank = t) =
      ∏ i : Fin t, (1 - (Fintype.card F : ℚ) ^ i.val / (Fintype.card F : ℚ) ^ k) := by
  classical
  let q : ℕ := Fintype.card F
  have hq : (q : ℚ) ≠ 0 := by
    change (Fintype.card F : ℚ) ≠ 0
    exact_mod_cast Fintype.card_ne_zero (α := F)
  have hequiv : {A : Matrix (Fin t) (Fin k) F // A.rank = t} ≃
      {A : Fin t → Fin k → F // LinearIndependent F A} :=
    Equiv.subtypeEquivRight rank_eq_row_count_iff
  have hcount : Nat.card {A : Matrix (Fin t) (Fin k) F // A.rank = t} =
      ∏ i : Fin t, (q ^ k - q ^ i.val) := by
    rw [Nat.card_congr hequiv, card_linearIndependent (K := F)]
    · simp [q]
    · simpa [Module.finrank_pi] using htk
  have hcard : Fintype.card (Matrix (Fin t) (Fin k) F) = (q ^ k) ^ t := by
    change Fintype.card (Fin t → Fin k → F) = (q ^ k) ^ t
    simp only [Fintype.card_pi_const, q]
  have hcast : ((∏ i : Fin t, (q ^ k - q ^ i.val) : ℕ) : ℚ) =
      ∏ i : Fin t, ((q : ℚ) ^ k - (q : ℚ) ^ i.val) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    have hpow : q ^ i.val ≤ q ^ k := Nat.pow_le_pow_right Fintype.card_pos (i.isLt.le.trans htk)
    rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_pow]
  have hden : (((q ^ k) ^ t : ℕ) : ℚ) = ∏ _i : Fin t, (q : ℚ) ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
  rw [uniformProbability_eq_card, hcount, hcard, hcast, hden, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_div, div_self (pow_ne_zero _ hq)]

private theorem one_sub_prod_one_sub_le_sum {ι : Type*} (s : Finset ι) (p : ι → ℚ)
    (hp₀ : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∀ i ∈ s, p i ≤ 1) :
    1 - (∏ i ∈ s, (1 - p i)) ≤ ∑ i ∈ s, p i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hs₀ i (hi : i ∈ s) := hp₀ i (Finset.mem_insert_of_mem hi)
    have hs₁ i (hi : i ∈ s) := hp₁ i (Finset.mem_insert_of_mem hi)
    have hprod := Finset.prod_le_one₀ (s := s) (f := fun i => 1 - p i)
      (fun i hi => sub_nonneg.mpr (hs₁ i hi)) (fun i hi => by linarith [hs₀ i hi])
    have hmul := mul_le_mul_of_nonneg_left hprod (hp₀ j (Finset.mem_insert_self _ _))
    have hsum := ih hs₀ hs₁
    calc
      1 - (1 - p j) * ∏ i ∈ s, (1 - p i) =
          (1 - ∏ i ∈ s, (1 - p i)) + p j * ∏ i ∈ s, (1 - p i) := by ring
      _ ≤ p j + ∑ i ∈ s, p i := by linarith

/-- A union bound on failure to get full row rank from ideal independent field coefficients. -/
theorem ideal_row_rank_failure_le (htk : t ≤ k) :
    1 - uniformProbability (fun A : Matrix (Fin t) (Fin k) F => A.rank = t) ≤
      ∑ i : Fin t, (Fintype.card F : ℚ) ^ i.val / (Fintype.card F : ℚ) ^ k := by
  rw [ideal_full_row_rank_probability htk]
  refine one_sub_prod_one_sub_le_sum _ _ (fun i _ => by positivity) (fun i _ => ?_)
  refine (div_le_one (by positivity)).mpr ?_
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := F)) (i.isLt.le.trans htk)

/-- A uniformly sampled new row lies in the span of `t` independent old rows with
probability `1 / |F|^(k-t)`. -/
theorem fresh_row_in_span_probability (A : Matrix (Fin t) (Fin k) F) (hrank : A.rank = t) :
    uniformProbability (fun a => a ∈ Submodule.span F (Set.range A.row)) =
      1 / (Fintype.card F : ℚ) ^ (k - t) := by
  have htk : t ≤ k := hrank ▸ A.rank_le_width
  have hdim : Module.finrank F (Submodule.span F (Set.range A.row)) = t :=
    A.rank_eq_finrank_span_row.symm.trans hrank
  have hq : (Fintype.card F : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := F)
  rw [uniformProbability_eq_card]
  change (Nat.card (Submodule.span F (Set.range A.row)) : ℚ) / Fintype.card (Fin k → F) = _
  rw [Module.natCard_eq_pow_finrank (K := F), hdim, Nat.card_eq_fintype_card,
    Fintype.card_pi_const, Nat.cast_pow, Nat.cast_pow]
  have hsub : k - (k - t) = t := by omega
  simpa only [hsub] using pow_sub_div_pow hq (Nat.sub_le k t)

/-- For a fixed full-row-rank matrix, each observation vector has the same ideal probability. -/
theorem full_row_rank_observations_uniform (A : Matrix (Fin t) (Fin k) F) (hrank : A.rank = t)
    (y : Fin t → F) :
    uniformProbability (fun m => observations A m = y) = 1 / (Fintype.card F : ℚ) ^ t := by
  have hsurj : Function.Surjective (observations A) :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hrank)
  obtain ⟨m, hm⟩ := hsurj y
  have hq : (Fintype.card F : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := F)
  rw [uniformProbability_eq_card]
  change (Nat.card (SeedFiber A y) : ℚ) / Fintype.card (Fin k → F) = _
  rw [seedFiber_card A m hm, hrank, Fintype.card_pi_const, Nat.cast_pow, Nat.cast_pow]
  exact pow_sub_div_pow hq (hrank ▸ A.rank_le_width)

/-- Append a scope to a transcript's coefficient matrix. -/
def appendObservationRow (A : Matrix (Fin t) (Fin k) F) (a : Fin k → F) :
    Matrix (Fin (t + 1)) (Fin k) F :=
  Matrix.of (Fin.snoc A.row a)

omit [Fintype F] in
private theorem appendObservationRow_eval (A : Matrix (Fin t) (Fin k) F)
    (a m : Fin k → F) : observations (appendObservationRow A a) m =
      Fin.snoc (observations A m) (a ⬝ᵥ m) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [appendObservationRow, Matrix.mulVec]
  · simp [appendObservationRow, Matrix.mulVec]

omit [Fintype F] in
private theorem appendObservationRow_eq_iff (A : Matrix (Fin t) (Fin k) F) (a m : Fin k → F)
    (y : Fin t → F) (z : F) :
    observations (appendObservationRow A a) m = Fin.snoc y z ↔
      observations A m = y ∧ a ⬝ᵥ m = z := by
  rw [appendObservationRow_eval]
  constructor
  · intro h
    exact ⟨funext (fun i => by simpa using congrFun h i.castSucc),
      by simpa using congrFun h (Fin.last t)⟩
  · rintro ⟨hy, hz⟩
    rw [hy, hz]

omit [Fintype F] in
/-- Logging the same row and right-hand side again leaves the candidate fiber unchanged. -/
theorem repeated_scope_does_not_change_fiber (A : Matrix (Fin t) (Fin k) F) (i : Fin t)
    (y : Fin t → F) (m : Fin k → F) :
    observations (appendObservationRow A (A.row i)) m = Fin.snoc y (y i) ↔
      observations A m = y := by
  rw [appendObservationRow_eq_iff]
  exact ⟨And.left, fun hm => ⟨hm, congrFun hm i⟩⟩

/-- When the new row extends the old row span, the old and new observations are jointly uniform
under a uniform full-field seed. -/
theorem next_observation_joint_uniform (A : Matrix (Fin t) (Fin k) F) (hrank : A.rank = t)
    {a : Fin k → F} (ha : a ∉ Submodule.span F (Set.range A.row)) (y : Fin t → F) (z : F) :
    uniformProbability (fun m => observations A m = y ∧ a ⬝ᵥ m = z) =
      1 / (Fintype.card F : ℚ) ^ (t + 1) := by
  have hevent : (fun m => observations A m = y ∧ a ⬝ᵥ m = z) =
      (fun m => observations (appendObservationRow A a) m = Fin.snoc y z) :=
    funext fun m => propext (appendObservationRow_eq_iff A a m y z).symm
  have hli : LinearIndependent F (appendObservationRow A a).row :=
    ((rank_eq_row_count_iff A).mp hrank).finSnoc ha
  rw [hevent]
  exact full_row_rank_observations_uniform _ ((rank_eq_row_count_iff _).mpr hli) _

/-- Conditioning on any prior observation vector leaves the new output uniform when the new row
is outside the span of the old rows. -/
theorem next_observation_conditional_uniform (A : Matrix (Fin t) (Fin k) F) (hrank : A.rank = t)
    {a : Fin k → F} (ha : a ∉ Submodule.span F (Set.range A.row)) (y : Fin t → F) (z : F) :
    uniformProbability (fun m => observations A m = y ∧ a ⬝ᵥ m = z) /
      uniformProbability (fun m => observations A m = y) = 1 / (Fintype.card F : ℚ) := by
  have hq : (Fintype.card F : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := F)
  rw [next_observation_joint_uniform A hrank ha, full_row_rank_observations_uniform A hrank,
    pow_succ]
  field_simp

end RankAndNext

section Profile

variable [Fintype F]

private theorem dotProduct_uniform_eq {d : Fin k → F} (hd : d ≠ 0) (a : F) :
    uniformProbability (fun row => row ⬝ᵥ d = a) = 1 / (Fintype.card F : ℚ) := by
  have hk : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    exact hd (Subsingleton.elim _ _)
  rw [uniformProbability_eq_card, dotProduct_fiber_card hd, Fintype.card_pi_const]
  push_cast
  have hq : (Fintype.card F : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := F)
  have hpow : (Fintype.card F : ℚ) ^ k =
      (Fintype.card F : ℚ) ^ (k - 1) * (Fintype.card F : ℚ) := by
    simpa [Nat.sub_add_cancel hk] using (pow_succ (Fintype.card F : ℚ) (k - 1))
  rw [hpow]
  field_simp

/-- Exact false acceptance for a fresh, independent full-field row and a fixed wrong candidate. -/
theorem false_grouping_probability {candidate truth : Fin k → F} (hne : candidate ≠ truth) :
    uniformProbability (fun row => row ⬝ᵥ candidate = row ⬝ᵥ truth) =
      1 / (Fintype.card F : ℚ) := by
  have htest : (fun row => row ⬝ᵥ candidate = row ⬝ᵥ truth) =
      (fun row => row ⬝ᵥ (candidate - truth) = 0) := by
    funext row
    exact propext (by rw [dotProduct_sub, sub_eq_zero])
  rw [htest]
  exact dotProduct_uniform_eq (sub_ne_zero.mpr hne) 0

/-- The profile requires nonzero scalars in the seed vector and in each row of base logs. -/
def allCoordinatesNonzero (x : Fin k → F) : Prop := ∀ j, x j ≠ 0

/-- The profile seed prior is uniform on the product of nonzero field elements under ideal
independent sampling with zero rejection. This support also models rows before output checking. -/
noncomputable def nonzeroCoordinateSupport (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Finset (Fin k → F) := by
  classical
  exact Finset.univ.filter allCoordinatesNonzero

private theorem nonzeroCoordinateSupport_nonempty : (nonzeroCoordinateSupport F k).Nonempty := by
  classical
  exact ⟨fun _ => 1, by simp [nonzeroCoordinateSupport, allCoordinatesNonzero]⟩

private theorem nonzeroCoordinateSupport_card :
    (nonzeroCoordinateSupport F k).card = (Fintype.card F - 1) ^ k := by
  classical
  have e : {row : Fin k → F // allCoordinatesNonzero row} ≃ (Fin k → Fˣ) :=
    Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight fun _ => unitsEquivNeZero.symm)
  unfold nonzeroCoordinateSupport
  rw [← Nat.subtype_card (p := allCoordinatesNonzero) (Finset.univ.filter allCoordinatesNonzero)
      (by simp),
    Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi_const, Fintype.card_units]

/-- The total variation distance of the ideal nonzero-seed prior from the full-field prior.
The bound holds for every event and is attained by the event that all coordinates are nonzero. -/
theorem nonzero_seed_total_variation :
    let support := nonzeroCoordinateSupport F k
    let δ := 1 - ((Fintype.card F - 1 : ℕ) : ℚ) ^ k / (Fintype.card F : ℚ) ^ k
    (∀ event, |uniformOnProbability support event - uniformProbability event| ≤ δ) ∧
    |uniformOnProbability support (· ∈ support) - uniformProbability (· ∈ support)| = δ := by
  have h := uniformOn_event_distance (nonzeroCoordinateSupport F k)
    nonzeroCoordinateSupport_nonempty
  rwa [nonzeroCoordinateSupport_card, Fintype.card_pi_const, Nat.cast_pow, Nat.cast_pow] at h

/-- Acceptance of the next row requires all its bases and the true pseudonym to be nonidentity. -/
noncomputable def acceptedRowSupport (truth : Fin k → F) : Finset (Fin k → F) := by
  classical
  exact (nonzeroCoordinateSupport F k).filter (fun row => row ⬝ᵥ truth ≠ 0)

/-- If the profile accepts the next row, its false-match probability differs from the ideal
`1 / |F|` by at most the rejected fraction of full-field rows. -/
theorem accepted_false_grouping_distance {candidate truth : Fin k → F}
    (hne : candidate ≠ truth) (haccept : (acceptedRowSupport truth).Nonempty) :
    |uniformOnProbability (acceptedRowSupport truth)
        (fun row => row ⬝ᵥ candidate = row ⬝ᵥ truth) - 1 / (Fintype.card F : ℚ)| ≤
      1 - ((acceptedRowSupport truth).card : ℚ) / (Fintype.card F : ℚ) ^ k := by
  have h := (uniformOn_event_distance (acceptedRowSupport truth) haccept).1
    (fun row => row ⬝ᵥ candidate = row ⬝ᵥ truth)
  rwa [false_grouping_probability hne, Fintype.card_pi_const, Nat.cast_pow] at h

/-- The probability loss from rejection is bounded by the loss for zero bases plus `1 / |F|`
for the identity pseudonym. The true seed must be nonzero. -/
theorem rejected_row_probability_le (truth : Fin k → F) (htruth : truth ≠ 0) :
    1 - ((acceptedRowSupport truth).card : ℚ) / (Fintype.card F : ℚ) ^ k ≤
      1 - ((Fintype.card F - 1 : ℕ) : ℚ) ^ k / (Fintype.card F : ℚ) ^ k +
        1 / (Fintype.card F : ℚ) := by
  classical
  let bad := (nonzeroCoordinateSupport F k).filter (fun row => ¬ row ⬝ᵥ truth ≠ 0)
  have hpartition : (acceptedRowSupport truth).card + bad.card =
      (nonzeroCoordinateSupport F k).card :=
    Finset.card_filter_add_card_filter_not (s := nonzeroCoordinateSupport F k)
      (fun row => row ⬝ᵥ truth ≠ 0)
  have hbad_subset : bad ⊆ Finset.univ.filter (fun row => row ⬝ᵥ truth = 0) := by
    intro row hrow
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_ne_iff.mp (Finset.mem_filter.mp hrow).2⟩
  have hbad : (bad.card : ℚ) / Fintype.card (Fin k → F) ≤ 1 / (Fintype.card F : ℚ) := by
    rw [← dotProduct_uniform_eq htruth 0]
    unfold uniformProbability uniformOnProbability
    rw [Finset.card_univ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hbad_subset)
      (by positivity)
  have hpartition_rat : ((acceptedRowSupport truth).card : ℚ) + bad.card =
      (nonzeroCoordinateSupport F k).card := by exact_mod_cast hpartition
  have hsplit := congrArg (fun x : ℚ => x / Fintype.card (Fin k → F)) hpartition_rat
  simp only [add_div] at hsplit
  have h : 1 - ((acceptedRowSupport truth).card : ℚ) / Fintype.card (Fin k → F) ≤
      1 - ((nonzeroCoordinateSupport F k).card : ℚ) / Fintype.card (Fin k → F) +
        1 / (Fintype.card F : ℚ) := by linarith
  simpa only [nonzeroCoordinateSupport_card, Fintype.card_pi_const, Nat.cast_pow] using h

/-- Profile rejection changes the test for a fixed wrong candidate by at most the combined
loss for zero bases and the identity true pseudonym. -/
theorem accepted_false_grouping_profile_distance {candidate truth : Fin k → F}
    (hne : candidate ≠ truth) (htruth : truth ≠ 0)
    (haccept : (acceptedRowSupport truth).Nonempty) :
    |uniformOnProbability (acceptedRowSupport truth)
        (fun row => row ⬝ᵥ candidate = row ⬝ᵥ truth) - 1 / (Fintype.card F : ℚ)| ≤
      1 - ((Fintype.card F - 1 : ℕ) : ℚ) ^ k / (Fintype.card F : ℚ) ^ k +
        1 / (Fintype.card F : ℚ) :=
  (accepted_false_grouping_distance hne haccept).trans (rejected_row_probability_le truth htruth)

/-- Restricting the seed to the profile never increases a transcript's candidate count. -/
theorem profile_seedFiber_card_le (A : Matrix (Fin t) (Fin k) F) {y : Fin t → F}
    (m₀ : Fin k → F) (hm₀ : observations A m₀ = y) :
    Nat.card {m : SeedFiber A y // allCoordinatesNonzero m.val} ≤
      Fintype.card F ^ (k - A.rank) := by
  rw [← seedFiber_card A m₀ hm₀]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end Profile

/-- Over a field with more than `k + 1` elements, a rank-deficient transcript that admits one
profile seed admits a distinct profile seed. Each coordinate rules out at most one scalar on an
affine line through the original seed. -/
theorem exists_other_profile_seed_of_rank_lt {F : Type*} [Field F] [Fintype F] {k t : ℕ}
    (A : Matrix (Fin t) (Fin k) F) (hrank : A.rank < k) (m : Fin k → F)
    (hm : allCoordinatesNonzero m) (hlarge : k + 1 < Fintype.card F) :
    ∃ m' : Fin k → F, m' ≠ m ∧ allCoordinatesNonzero m' ∧
      observations A m' = observations A m := by
  classical
  obtain ⟨v, hne, hv⟩ := exists_other_seed_of_rank_lt A hrank m
  let d := v - m
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hkernel : observations A d = 0 := by
    change observations A (v - m) = 0
    rw [map_sub, hv, sub_self]
  let bad := (Finset.univ : Finset (Fin k)).image (fun i => -m i / d i)
  let forbidden := insert 0 bad
  have hbad : bad.card ≤ k := by
    simpa [bad] using Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
      (f := fun i => -m i / d i)
  have hforbidden : forbidden.card ≤ k + 1 :=
    (Finset.card_insert_le 0 bad).trans (Nat.add_le_add_right hbad 1)
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ forbidden := by
    by_contra! h
    have huniv : forbidden = Finset.univ := Finset.eq_univ_of_forall h
    rw [huniv, Finset.card_univ] at hforbidden
    omega
  have ha₀ : a ≠ 0 := by
    intro eq
    exact ha (eq ▸ Finset.mem_insert_self _ _)
  refine ⟨m + a • d, ?_, ?_, ?_⟩
  · intro eq
    exact (smul_ne_zero ha₀ hd) (add_left_cancel (eq.trans (add_zero m).symm))
  · intro i hi
    change m i + a * d i = 0 at hi
    by_cases hdi : d i = 0
    · exact hm i (by simpa [hdi] using hi)
    · apply ha
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_univ _, (div_eq_iff hdi).mpr ?_⟩
      calc
        -m i = -m i + (m i + a * d i) := by rw [hi, add_zero]
        _ = a * d i := by rw [← add_assoc, neg_add_cancel, zero_add]
  · rw [map_add, map_smul, hkernel, smul_zero, add_zero]

end Pseudonym
