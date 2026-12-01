-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Pseudonym.ThresholdBounds
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Polynomial observations after normalized discrete logarithms

The logged output in each scope is assumed to have been normalized with respect to its
known nonidentity base. The resulting scalar is the seed polynomial evaluated at that
scope's scalar point. A zero scalar point is valid: its row is `(1, 0, …, 0)` when `k > 0`.
The linear-algebra results take the scalar points as given. The probability results use
specified uniform finite sample spaces, with independent scalar outputs at distinct random
oracle inputs modeled by a uniform table of field elements.
-/

namespace Pseudonym

open Matrix Polynomial

variable {F : Type*} [Field F] {k t : ℕ}

/-- The polynomial whose coefficients in ascending order are the seed coordinates. -/
noncomputable def seedPolynomial (m : Fin k → F) : F[X] :=
  open scoped Classical in Polynomial.ofFn k m

/-- Each scalar point contributes the row of ascending powers, starting at `1`. -/
def polynomialObservationMatrix (x : Fin t → F) (k : ℕ) : Matrix (Fin t) (Fin k) F :=
  Matrix.of (fun i j => x i ^ j.val)

/-- The normalized log at one scalar point is the polynomial evaluation. -/
theorem polynomial_observations_apply (x : Fin t → F) (m : Fin k → F) (i : Fin t) :
    observations (polynomialObservationMatrix x k) m i = (seedPolynomial m).eval (x i) := by
  classical
  simp [seedPolynomial, Polynomial.ofFn_eq_sum_monomial, polynomialObservationMatrix, Polynomial.eval_finsetSum,
    Matrix.mulVec, dotProduct, mul_comm]

/-- The scalar point zero reveals the constant coefficient. -/
theorem seedPolynomial_eval_zero (hk : 0 < k) (m : Fin k → F) :
    (seedPolynomial m).eval 0 = m ⟨0, hk⟩ := by
  classical
  rw [← Polynomial.coeff_zero_eq_eval_zero, seedPolynomial, Polynomial.ofFn_coeff_eq_val_of_lt m hk]

/-- Distinct scalar points give a Vandermonde matrix of rank `min t k`. -/
theorem polynomialObservationMatrix_rank (x : Fin t → F) (hx : Function.Injective x) :
    (polynomialObservationMatrix x k).rank = min t k := by
  let A := polynomialObservationMatrix x k
  let rows := Fin.castLE (min_le_left t k)
  let cols := Fin.castLE (min_le_right t k)
  have hsquare : A.submatrix rows cols = Matrix.vandermonde (x ∘ rows) := rfl
  have hdet : (Matrix.vandermonde (x ∘ rows)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (hx.comp (Fin.castLE_injective (min_le_left t k)))
  have hminor : (A.submatrix rows cols).rank = min t k := by
    rw [hsquare, Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  refine le_antisymm (le_min A.rank_le_height A.rank_le_width) ?_
  rw [← hminor]
  exact A.rank_submatrix_le rows cols

/-- Fewer than `k` distinct scalar points leave `|F|^(k-t)` full-field seeds for each
consistent transcript. -/
theorem polynomial_seedFiber_card [Fintype F] (x : Fin t → F) (hx : Function.Injective x)
    (htk : t ≤ k) {y : Fin t → F} (m : Fin k → F)
    (hm : ∀ i, (seedPolynomial m).eval (x i) = y i) :
    Nat.card (SeedFiber (polynomialObservationMatrix x k) y) = Fintype.card F ^ (k - t) := by
  have hobs : observations (polynomialObservationMatrix x k) m = y :=
    funext fun i => (polynomial_observations_apply x m i).trans (hm i)
  rw [seedFiber_card _ m hobs, polynomialObservationMatrix_rank x hx, min_eq_left htk]

/-- Fewer than `k` distinct scalar points leave a second profile seed when the field is large
and a seed with nonzero coordinates fits the observations. -/
theorem polynomial_exists_other_profile_seed [Fintype F] (x : Fin t → F)
    (hx : Function.Injective x) (htk : t < k) (m : Fin k → F)
    (hm : allCoordinatesNonzero m) (hlarge : k + 1 < Fintype.card F) :
    ∃ m' : Fin k → F, m' ≠ m ∧ allCoordinatesNonzero m' ∧
      ∀ i, (seedPolynomial m').eval (x i) = (seedPolynomial m).eval (x i) := by
  have hrank : (polynomialObservationMatrix x k).rank < k := by
    rw [polynomialObservationMatrix_rank x hx, min_eq_left htk.le]
    exact htk
  obtain ⟨m', hne, hprofile, hobs⟩ :=
    exists_other_profile_seed_of_rank_lt (polynomialObservationMatrix x k) hrank m hm hlarge
  refine ⟨m', hne, hprofile, fun i => ?_⟩
  rw [← polynomial_observations_apply x m' i, ← polynomial_observations_apply x m i]
  exact congrFun hobs i

/-- With `k` distinct known scalar points from one origin, every vector of normalized logs
interpolates to exactly one candidate seed. -/
theorem polynomial_existsUnique_seed_of_known_origin (x : Fin k → F)
    (hx : Function.Injective x) (y : Fin k → F) :
    ∃! m : Fin k → F, ∀ i, (seedPolynomial m).eval (x i) = y i := by
  have hrank : (polynomialObservationMatrix x k).rank = k := by
    rw [polynomialObservationMatrix_rank x hx, min_self]
  simpa only [funext_iff, polynomial_observations_apply] using
    existsUnique_seed_of_square_full_rank (polynomialObservationMatrix x k) hrank y

/-- Once a seed fits `k` distinct known scalar points, a further observation extends the
transcript exactly when the recovered polynomial evaluates to its observed log at that point. -/
theorem polynomial_additional_observation_consistent_iff (x : Fin k → F)
    (hx : Function.Injective x) (y : Fin k → F) (m : Fin k → F)
    (hm : ∀ i, (seedPolynomial m).eval (x i) = y i) (z value : F) :
    (∃ m' : Fin k → F, (∀ i, (seedPolynomial m').eval (x i) = y i) ∧
      (seedPolynomial m').eval z = value) ↔ (seedPolynomial m).eval z = value := by
  obtain ⟨candidate, _, hunique⟩ := polynomial_existsUnique_seed_of_known_origin x hx y
  constructor
  · rintro ⟨m', hm', hz⟩
    rwa [(hunique m' hm').trans (hunique m hm).symm] at hz
  · exact fun hz => ⟨m, hm, hz⟩

/-- At a fresh distinct scalar point, the conditional prediction from fewer than `k` prior
observations is uniform under the full-field uniform seed prior. -/
theorem polynomial_next_observation_conditional_uniform [Fintype F]
    (x : Fin t → F) (hx : Function.Injective x) (htk : t < k)
    (y : Fin t → F) {z : F} (hz : z ∉ Set.range x) (value : F) :
    uniformProbability (fun m : Fin k → F =>
      (∀ i, (seedPolynomial m).eval (x i) = y i) ∧ (seedPolynomial m).eval z = value) /
      uniformProbability (fun m : Fin k → F => ∀ i, (seedPolynomial m).eval (x i) = y i) =
        1 / (Fintype.card F : ℚ) := by
  have hi : Function.Injective (Fin.snoc x z) := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · intro h
      exact (hz ⟨j, by simpa using h.symm⟩).elim
    · intro h
      exact (hz ⟨i, by simpa using h⟩).elim
    · intro h
      exact congrArg Fin.castSucc (hx (by simpa using h))
  have hprior : (polynomialObservationMatrix x k).rank = t := by
    rw [polynomialObservationMatrix_rank x hx, min_eq_left htk.le]
  have hnext : (polynomialObservationMatrix (Fin.snoc x z) k).rank = t + 1 := by
    rw [polynomialObservationMatrix_rank _ hi, min_eq_left htk]
  have hevent : (fun m : Fin k → F =>
      (∀ i, (seedPolynomial m).eval (x i) = y i) ∧ (seedPolynomial m).eval z = value) =
      (fun m => observations (polynomialObservationMatrix (Fin.snoc x z) k) m =
        Fin.snoc y value) := by
    funext m
    rw [funext_iff]
    simp only [polynomial_observations_apply]
    exact propext ⟨fun h i => Fin.lastCases (by simpa using h.2)
      (fun j => by simpa using h.1 j) i,
      fun h => ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last t)⟩⟩
  have hpriorEvent : (fun m : Fin k → F => ∀ i, (seedPolynomial m).eval (x i) = y i) =
      (fun m => observations (polynomialObservationMatrix x k) m = y) := by
    funext m
    rw [funext_iff]
    simp only [polynomial_observations_apply]
  have hq : (Fintype.card F : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := F)
  rw [hevent, hpriorEvent, full_row_rank_observations_uniform _ hnext,
    full_row_rank_observations_uniform _ hprior, pow_succ]
  field_simp

section RootBound

private theorem polynomial_match_card_le {candidate truth : Fin k → F}
    (hne : candidate ≠ truth) (support : Finset F) :
    letI := Classical.decEq F
    (support.filter (fun z => (seedPolynomial candidate).eval z =
      (seedPolynomial truth).eval z)).card ≤ k - 1 := by
  classical
  let p := seedPolynomial candidate - seedPolynomial truth
  have hp : p ≠ 0 := by
    change seedPolynomial candidate - seedPolynomial truth ≠ 0
    rw [sub_ne_zero]
    exact (Polynomial.injective_ofFn k).ne hne
  have hdegree : p.natDegree < k := by
    apply (Polynomial.natDegree_lt_iff_degree_lt hp).mpr
    exact (Polynomial.degree_sub_le _ _).trans_lt
      (max_lt (Polynomial.ofFn_degree_lt _) (Polynomial.ofFn_degree_lt _))
  refine (Polynomial.card_le_degree_of_subset_roots (p := p) ?_).trans (by omega)
  intro z hz
  rw [Polynomial.mem_roots hp, Polynomial.IsRoot]
  dsimp only [p]
  rw [Polynomial.eval_sub, sub_eq_zero]
  exact (Finset.mem_filter.mp (Finset.mem_def.mpr hz)).2

/-- A fixed wrong candidate matches on at most `(k - 1) / |S|` of any nonempty uniform
support `S`. This applies in particular to supports selected by acceptance checks. -/
theorem polynomial_false_grouping_on_probability_le {candidate truth : Fin k → F}
    (hne : candidate ≠ truth) (support : Finset F) (hs : support.Nonempty) :
    uniformOnProbability support (fun z => (seedPolynomial candidate).eval z =
      (seedPolynomial truth).eval z) ≤ ((k - 1 : ℕ) : ℚ) / support.card := by
  classical
  unfold uniformOnProbability
  exact div_le_div_of_nonneg_right (by exact_mod_cast polynomial_match_card_le hne support)
    (by exact_mod_cast (Finset.card_pos.mpr hs).le)

variable [Fintype F]

/-- A fixed wrong candidate matches at a fresh independent uniform full-field point
with probability at most `(k - 1) / |F|`. -/
theorem polynomial_false_grouping_probability_le {candidate truth : Fin k → F}
    (hne : candidate ≠ truth) :
    uniformProbability (fun z => (seedPolynomial candidate).eval z =
      (seedPolynomial truth).eval z) ≤ ((k - 1 : ℕ) : ℚ) / Fintype.card F := by
  simpa only [uniformProbability, Finset.card_univ] using
    polynomial_false_grouping_on_probability_le hne Finset.univ Finset.univ_nonempty

/-- With a nonidentity base, the scalar points accepted by the identity-output check. -/
noncomputable def polynomialAcceptedPointSupport (truth : Fin k → F) : Finset F := by
  classical
  exact Finset.univ.filter (fun z => (seedPolynomial truth).eval z ≠ 0)

/-- A nonzero seed rejects at most `k - 1` full-field points in the identity-output check. -/
theorem polynomial_acceptedPointSupport_card_lower (truth : Fin k → F) (htruth : truth ≠ 0) :
    Fintype.card F - (k - 1) ≤ (polynomialAcceptedPointSupport truth).card := by
  classical
  have hzero : (seedPolynomial (0 : Fin k → F)) = 0 := by simp [seedPolynomial]
  have hbad : (Finset.univ.filter (fun z => (seedPolynomial truth).eval z = 0)).card ≤ k - 1 := by
    simpa only [hzero, Polynomial.eval_zero] using
      polynomial_match_card_le htruth (Finset.univ : Finset F)
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
    (fun z => (seedPolynomial truth).eval z ≠ 0)
  simp only [not_ne_iff, Finset.card_univ] at hsplit
  unfold polynomialAcceptedPointSupport
  omega

/-- After rejection on a nonidentity fixed base, the wrong-candidate matching probability
uses the size of the accepted uniform support as its denominator. -/
theorem polynomial_accepted_false_grouping_probability_le {candidate truth : Fin k → F}
    (hne : candidate ≠ truth) (haccept : (polynomialAcceptedPointSupport truth).Nonempty) :
    uniformOnProbability (polynomialAcceptedPointSupport truth)
        (fun z => (seedPolynomial candidate).eval z = (seedPolynomial truth).eval z) ≤
      ((k - 1 : ℕ) : ℚ) / (polynomialAcceptedPointSupport truth).card :=
  polynomial_false_grouping_on_probability_le hne _ haccept

/-- The profile accepts a nonidentity scope base and a pseudonym distinct from both the
identity and the designated fixed generator `BP1`. The base can vary with the point. -/
noncomputable def polynomialProfileAcceptedPointSupport {G : Type*}
    [AddCommGroup G] [Module F G] (truth : Fin k → F) (base : F → G) (BP1 : G) : Finset F := by
  classical
  exact Finset.univ.filter fun z =>
    let nym := (seedPolynomial truth).eval z • base z
    base z ≠ 0 ∧ nym ≠ 0 ∧ nym ≠ BP1

/-- The profile's conditional matching bound uses the size of the support after applying all
public checks. The fixed generator is checked in the group at each point. -/
theorem polynomial_profile_false_grouping_probability_le {G : Type*} [AddCommGroup G]
    [Module F G] {candidate truth : Fin k → F} (hne : candidate ≠ truth)
    (base : F → G) (BP1 : G)
    (haccept : (polynomialProfileAcceptedPointSupport truth base BP1).Nonempty) :
    uniformOnProbability (polynomialProfileAcceptedPointSupport truth base BP1)
        (fun z => (seedPolynomial candidate).eval z = (seedPolynomial truth).eval z) ≤
      ((k - 1 : ℕ) : ℚ) / (polynomialProfileAcceptedPointSupport truth base BP1).card :=
  polynomial_false_grouping_on_probability_le hne _ haccept

end RootBound

section ScalarTable

variable [Fintype F]

private theorem table_entry_card (i : Fin t) (v : F) :
    Nat.card {x : Fin t → F // x i = v} = Fintype.card F ^ (t - 1) := by
  classical
  let d : Fin t → F := Pi.single i 1
  have hd : d ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [d] using congrFun h i)
  simpa only [d, dotProduct_single, mul_one] using dotProduct_fiber_card hd v

private theorem table_equal_entries_card {i j : Fin t} (hne : i ≠ j) :
    Nat.card {x : Fin t → F // x i = x j} = Fintype.card F ^ (t - 1) := by
  classical
  let d : Fin t → F := Pi.single i 1 - Pi.single j 1
  have hd : d ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [d, hne] using congrFun h i)
  simpa only [d, dotProduct_sub, dotProduct_single, mul_one, sub_eq_zero] using
    dotProduct_fiber_card hd 0

private theorem table_event_probability_le {event : (Fin t → F) → Prop}
    (ht : 0 < t) (n : ℕ) (hcount : Nat.card {x : Fin t → F // event x} ≤
      n * Fintype.card F ^ (t - 1)) :
    uniformProbability event ≤ (n : ℚ) / Fintype.card F := by
  classical
  let q : ℚ := Fintype.card F
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos (α := F)
  have hcard : (Fintype.card (Fin t → F) : ℚ) = q ^ t := by
    simp [q]
  unfold uniformProbability uniformOnProbability
  rw [Finset.card_univ, ← Nat.subtype_card (p := event) (Finset.univ.filter event) (by simp), hcard]
  calc
    (Nat.card {x : Fin t → F // event x} : ℚ) / q ^ t ≤
        (n : ℚ) * q ^ (t - 1) / q ^ t :=
      div_le_div_of_nonneg_right (by dsimp [q]; exact_mod_cast hcount) (by positivity)
    _ = (n : ℚ) / q := by
      rw [show q ^ t = q ^ (t - 1) * q by
        rw [← pow_succ, Nat.sub_add_cancel ht]]
      field_simp

private theorem table_collision_card_le :
    Nat.card {x : Fin t → F // ¬ Function.Injective x} ≤
      t.choose 2 * Fintype.card F ^ (t - 1) := by
  classical
  let pairs : Finset (Fin t × Fin t) :=
    ((Finset.univ : Finset (Fin t)) ×ˢ Finset.univ).filter (fun ij => ij.1 < ij.2)
  let matchingTables := fun ij : Fin t × Fin t =>
    (Finset.univ : Finset (Fin t → F)).filter (fun x => x ij.1 = x ij.2)
  rw [Nat.subtype_card (Finset.univ.filter (fun x : Fin t → F => ¬ Function.Injective x))
    (by simp)]
  have hsubset : (Finset.univ.filter (fun x : Fin t → F => ¬ Function.Injective x)) ⊆
      pairs.biUnion matchingTables := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    rw [Function.Injective] at h
    push Not at h
    obtain ⟨i, j, heq, hne⟩ := h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(i, j), by simp [pairs, hlt], by simp [matchingTables, heq]⟩
    · exact Finset.mem_biUnion.mpr ⟨(j, i), by simp [pairs, hgt], by simp [matchingTables, heq]⟩
  have hpairs : pairs.card = t.choose 2 := by
    simpa only [pairs, Finset.card_univ, Fintype.card_fin] using
      Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin t)))
  calc
    _ ≤ (pairs.biUnion matchingTables).card := Finset.card_le_card hsubset
    _ ≤ ∑ ij ∈ pairs, (matchingTables ij).card := Finset.card_biUnion_le
    _ = _ := by
      rw [← hpairs]
      apply Finset.sum_const_nat
      intro ij hij
      have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
      rw [← Nat.subtype_card (p := fun x => x ij.1 = x ij.2) (matchingTables ij) (by simp [matchingTables])]
      exact table_equal_entries_card hlt.ne

private theorem table_zero_card_le :
    Nat.card {x : Fin t → F // ∃ i, x i = 0} ≤ t * Fintype.card F ^ (t - 1) := by
  classical
  let zeros := fun i : Fin t => (Finset.univ : Finset (Fin t → F)).filter (fun x => x i = 0)
  have hset : Finset.univ.filter (fun x : Fin t → F => ∃ i, x i = 0) =
      Finset.univ.biUnion zeros := by
    ext x
    simp [zeros]
  rw [Nat.subtype_card (Finset.univ.filter (fun x : Fin t → F => ∃ i, x i = 0))
    (by simp), hset]
  calc
    _ ≤ ∑ i : Fin t, (zeros i).card := Finset.card_biUnion_le
    _ = ∑ _ : Fin t, Fintype.card F ^ (t - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Nat.subtype_card (p := fun x => x i = 0) (zeros i) (by simp [zeros])]
      exact table_entry_card i 0
    _ = _ := by simp

/-- Among `t` distinct oracle inputs, the probability of any repeated scalar output is at
most `choose(t, 2) / |F|` for the ideal table with independent full-field entries. -/
theorem polynomial_ro_collision_probability_le :
    uniformProbability (fun x : Fin t → F => ¬ Function.Injective x) ≤
      (t.choose 2 : ℚ) / Fintype.card F := by
  by_cases ht : 0 < t
  · exact table_event_probability_le ht _ table_collision_card_le
  · have : t = 0 := by omega
    subst t
    simp [uniformProbability, uniformOnProbability, Function.injective_of_subsingleton]

/-- The probability that an ideal `t`-entry table contains a zero scalar output is at most
`t / |F|`. Zero itself is an admissible polynomial point. -/
theorem polynomial_ro_zero_probability_le :
    uniformProbability (fun x : Fin t → F => ∃ i, x i = 0) ≤ (t : ℚ) / Fintype.card F := by
  by_cases ht : 0 < t
  · exact table_event_probability_le ht _ table_zero_card_le
  · have : t = 0 := by omega
    subst t
    simp [uniformProbability, uniformOnProbability]

/-- If an application tracks both scalar collisions and zero outputs in an ideal table,
their union has probability at most `(choose(t, 2) + t) / |F|`. -/
theorem polynomial_ro_collision_or_zero_probability_le :
    uniformProbability (fun x : Fin t → F => ¬ Function.Injective x ∨ ∃ i, x i = 0) ≤
      ((t.choose 2 + t : ℕ) : ℚ) / Fintype.card F := by
  classical
  let collisions := @Finset.filter (Fin t → F) (fun x => ¬ Function.Injective x)
    (Classical.decPred _) Finset.univ
  let zeros := @Finset.filter (Fin t → F) (fun x => ∃ i, x i = 0)
    (Classical.decPred _) Finset.univ
  have hset : @Finset.filter (Fin t → F) (fun x => ¬ Function.Injective x ∨ ∃ i, x i = 0)
      (Classical.decPred _) Finset.univ = collisions ∪ zeros := by
    ext x
    simp [collisions, zeros]
  calc
    _ ≤ uniformProbability (fun x : Fin t → F => ¬ Function.Injective x) +
        uniformProbability (fun x : Fin t → F => ∃ i, x i = 0) := by
      unfold uniformProbability uniformOnProbability
      rw [hset, ← add_div, ← Nat.cast_add]
      apply div_le_div_of_nonneg_right _ (by positivity)
      change (((collisions ∪ zeros).card : ℕ) : ℚ) ≤ (↑(collisions.card + zeros.card) : ℚ)
      exact_mod_cast Finset.card_union_le collisions zeros
    _ ≤ _ := by
      rw [Nat.cast_add, add_div]
      exact add_le_add polynomial_ro_collision_probability_le polynomial_ro_zero_probability_le

end ScalarTable

end Pseudonym
