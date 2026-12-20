-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Table.Core

/-!
# 3.6 The shape and the success of the star algorithm on a table

* `tableStar_shape`: every output `(c, outs)` has an accepted centre, and for each proof `i` a
  rerun `outs i = T (update c j x)` at the base position `j`, with `x ≠ c j`, good for proof `i`.
* `prEvent_tableStar_isSome`: the success probability is the average over centres of "accepted
  and every round finds a good value in its pool".
* `tableStar_success`: `Pr[acc] − m'·P/N ≤ Pr[success]`. A round fails only when its good set is
  the centre's own value; per proof and position such centres weigh at most `1/N`
  (`avg_fail_le`).
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] {P m' : ℕ}
  {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
  (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)

/-- **(T), shape.** -/
theorem tableStar_shape {c : Fin P → Chal} {outs : Fin m' → α} {n : ℕ}
    (h : (some (c, outs), n) ∈ support (tableStar T acc idx ver)) :
    acc c (T c) = true ∧ ∀ i, ∃ j x, idx i (T c) = some j ∧ x ≠ c j ∧
      outs i = T (Function.update c j x) ∧ idx i (outs i) = some j ∧
        ver i (outs i) x = true := by
  rw [tableStar, support_map, Set.mem_image] at h
  obtain ⟨z, hz, hzeq⟩ := h
  rw [run_starCore, mem_support_bind_iff] at hz
  obtain ⟨c', -, hz⟩ := hz
  split_ifs at hz with hacc
  · rw [support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    cases hy1 : y.1 with
    | none => simp [hy1] at hzeq
    | some rs =>
      simp only [hy1, Option.map_some, Prod.mk.injEq, Option.some.injEq] at hzeq
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hzeq
      refine ⟨hacc, fun i => ?_⟩
      obtain ⟨s₁, z₁, hz₁, h₁⟩ := untilFail_sound T _ 1 hy rs hy1 i
      obtain ⟨j, hj, hx, ha, hidx, hver⟩ :=
        roundAt_sound T idx ver c' (T c') i s₁ hz₁ (x := (rs i).1) (a := (rs i).2) (by rw [h₁])
      exact ⟨j, (rs i).1, hj, hx, ha, hidx, hver⟩
  · rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp at hzeq

/-- A constant event has probability `1` or `0`. -/
theorem prEvent_const_map {β : Type} (mx : ProbComp β) (P₀ : Prop) [Decidable P₀] :
    prEvent ((fun _ => P₀) <$> mx) = if P₀ then 1 else 0 := by
  rw [map_eq_bind_pure_comp]
  simp only [Function.comp_def]
  rw [OracleComp.prEvent_bind_const, prEvent_pure_prop]

/-- **The success probability.** -/
theorem prEvent_tableStar_isSome :
    Pr{let r ← tableStar T acc idx ver}[r.1.isSome] =
      ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ *
        (if acc c (T c) = true ∧ ∀ i, roundOk T idx ver c (T c) i = true then 1 else 0) := by
  have h1 : Pr{let r ← tableStar T acc idx ver}[r.1.isSome] =
      prEvent ((fun z => z.1.isSome = true) <$>
        (simulateQ (coins (S := ℕ) + counted T) (starCore acc idx ver)).run 0) := by
    simp [tableStar, Functor.map_map]
  rw [h1, run_starCore, prEvent_bind_eq_sum_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  congr 1
  by_cases hacc : acc c (T c) = true
  · simp only [hacc, ↓reduceIte, true_and, Functor.map_map, Option.isSome_map]
    have hsupp : ∀ y ∈ support ((simulateQ (coins (S := ℕ) + counted T)
        (untilFail (roundAt idx ver c (T c)))).run 1),
        (y.1.isSome = true) ↔ (∀ i, roundOk T idx ver c (T c) i = true) := by
      intro y hy
      rw [untilFail_isSome T _ (roundOk T idx ver c (T c))
        (fun i s z hz => roundAt_isSome T idx ver c (T c) i s hz) 1 y hy]
      simp
    rw [prEvent_congr_of_support _ _ _ hsupp, prEvent_const_map]
  · simp only [hacc, Bool.false_eq_true, ↓reduceIte, false_and, map_pure]
    rw [prEvent_pure_prop]
    simp

omit [SampleableType Chal] in
/-- A round fails only when its good set is the centre's own value. -/
theorem goodSet_eq_singleton_of_not_roundOk
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    {c : Fin P → Chal} (hacc : acc c (T c) = true) {i : Fin m'} {j : Fin P}
    (hj : idx i (T c) = some j) (hok : roundOk T idx ver c (T c) i = false) :
    goodSet T idx ver i j c = {c j} := by
  have hc := goodX_centre T acc idx ver hT hacc hj
  have hcount := countP_pool_add_one T idx ver i j c hc
  simp only [roundOk, hj, decide_eq_false_iff_not, not_le, Nat.lt_one_iff] at hok
  rw [hok, zero_add] at hcount
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcount.symm
  have hmem : c j ∈ goodSet T idx ver i j c := by simp [goodSet, hc]
  rw [ha] at hmem ⊢
  rw [Finset.mem_singleton.mp hmem]

omit [DecidableEq Chal] in
/-- The acceptance probability of a uniform centre, as an average. -/
theorem prEvent_acc_eq :
    Pr{let c ← $ᵗ (Fin P → Chal)}[acc c (T c) = true] =
      ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ * (if acc c (T c) = true then 1 else 0) := by
  have h := prEvent_bind_eq_sum_fintype ($ᵗ (Fin P → Chal))
    (fun c => (pure c : ProbComp (Fin P → Chal))) (fun c => acc c (T c) = true)
  rw [bind_pure] at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, map_pure, prEvent_pure_prop]

/-- **(T), success.** -/
theorem tableStar_success
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true) :
    Pr{let c ← $ᵗ (Fin P → Chal)}[acc c (T c) = true] - (m' * P : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← tableStar T acc idx ver}[r.1.isSome] := by
  classical
  rw [tsub_le_iff_right, prEvent_acc_eq, prEvent_tableStar_isSome]
  set w := (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹
  let B : Fin m' → Fin P → (Fin P → Chal) → Prop := fun i j c =>
    acc c (T c) = true ∧ idx i (T c) = some j ∧ roundOk T idx ver c (T c) i = false
  have hpt : ∀ c, w * (if acc c (T c) = true then 1 else 0) ≤
      w * (if acc c (T c) = true ∧ ∀ i, roundOk T idx ver c (T c) i = true then 1 else 0) +
        ∑ i, ∑ j, w * (if B i j c then 1 else 0) := by
    intro c
    by_cases hacc : acc c (T c) = true
    · by_cases hall : ∀ i, roundOk T idx ver c (T c) i = true
      · simp [hacc, hall]
      · rw [not_forall] at hall
        obtain ⟨i, hi⟩ := hall
        obtain ⟨j, hj, -⟩ := hT c hacc i
        have hB : B i j c := ⟨hacc, hj, by simpa using hi⟩
        calc w * (if acc c (T c) = true then 1 else 0) = w * (if B i j c then 1 else 0) := by
              simp [hacc, hB]
          _ ≤ ∑ j, w * (if B i j c then 1 else 0) :=
              Finset.single_le_sum (f := fun j => w * (if B i j c then 1 else 0))
                (fun _ _ => zero_le) (Finset.mem_univ j)
          _ ≤ ∑ i, ∑ j, w * (if B i j c then 1 else 0) :=
              Finset.single_le_sum (f := fun i => ∑ j, w * (if B i j c then 1 else 0))
                (fun _ _ => zero_le) (Finset.mem_univ i)
          _ ≤ _ := le_add_self
    · simp [hacc]
  have hfail : ∀ i j, ∑ c, w * (if B i j c then 1 else 0) ≤ (Fintype.card Chal : ℝ≥0∞)⁻¹ :=
    fun i j => avg_fail_le (fun j c => goodSet T idx ver i j c) (goodSet_update T idx ver i)
      (B i j) j fun c hc => goodSet_eq_singleton_of_not_roundOk T acc idx ver hT hc.1 hc.2.1 hc.2.2
  calc _ ≤ ∑ c, (w * (if acc c (T c) = true ∧ ∀ i, roundOk T idx ver c (T c) i = true
          then 1 else 0) + ∑ i, ∑ j, w * (if B i j c then 1 else 0)) :=
        Finset.sum_le_sum fun c _ => hpt c
    _ = ∑ c, w * (if acc c (T c) = true ∧ ∀ i, roundOk T idx ver c (T c) i = true
          then 1 else 0) + ∑ i, ∑ j, ∑ c, w * (if B i j c then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ ∑ c, w * (if acc c (T c) = true ∧ ∀ i, roundOk T idx ver c (T c) i = true
          then 1 else 0) + ∑ _i : Fin m', ∑ _j : Fin P, (Fintype.card Chal : ℝ≥0∞)⁻¹ :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hfail i j)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.div_eq_inv_mul, mul_comm _ (m' * P : ℝ≥0∞), mul_assoc]

end Star
