-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Table.Good
import Socket.Proofs.Table.Count
import Star.Table.Success
import StarSharp.Defs

/-!
# P1.5 (T′) with compatibility: shape and success

* `compatTable_shape`: every output has an accepted centre and, per proof, a rerun at the base
  position with a compatible value, good for the proof.
* `prEvent_compatTable_isSome`: the success probability is the average over centres of "accepted
  and every compatible round finds a good value in its pool".
* `compatTable_success`: `Pr[acc] − d·P·ℓ/N ≤ Pr[success]`, as star-sharp's
  `tableStar_success_sharp`: a failing compatible round has a good set of at most `ℓ` values
  (`card_goodSet_le_of_not_roundOk`), and per position the failing weight is at most `d·ℓ/N`
  (`avg_fail_mult_ell`).
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] {P m' : ℕ}
  {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
  (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)
  (compat : Fin m' → Chal → Chal → Bool)

/-- **(T′), shape.** -/
theorem compatTable_shape {c : Fin P → Chal} {outs : Fin m' → α} {n : ℕ}
    (h : (some (c, outs), n) ∈ support (compatTable T acc idx ver compat)) :
    acc c (T c) = true ∧ ∀ i, ∃ j x, idx i (T c) = some j ∧ compat i (c j) x = true ∧
      outs i = T (Function.update c j x) ∧ idx i (outs i) = some j ∧
        ver i (outs i) x = true := by
  rw [compatTable, support_map, Set.mem_image] at h
  obtain ⟨z, hz, hzeq⟩ := h
  rw [run_compatCore, mem_support_bind_iff] at hz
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
      obtain ⟨j, hj, -, ha, hidx, hver⟩ :=
        roundAt_sound T idx (verB idx ver compat c' (T c')) c' (T c') i s₁ hz₁
          (x := (rs i).1) (a := (rs i).2) (by rw [h₁])
      simp only [verB, hj, Bool.and_eq_true] at hver
      exact ⟨j, (rs i).1, hj, hver.2, ha, hidx, hver.1⟩
  · rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp at hzeq

/-- **The success probability.** -/
theorem prEvent_compatTable_isSome :
    Pr{let r ← compatTable T acc idx ver compat}[r.1.isSome] =
      ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ *
        (if acc c (T c) = true ∧
          ∀ i, roundOk T idx (verB idx ver compat c (T c)) c (T c) i = true then 1 else 0) := by
  have h1 : Pr{let r ← compatTable T acc idx ver compat}[r.1.isSome] =
      prEvent ((fun z => z.1.isSome = true) <$>
        (simulateQ (coins (S := ℕ) + counted T) (compatCore acc idx ver compat)).run 0) := by
    simp [compatTable, Functor.map_map]
  rw [h1, run_compatCore, prEvent_bind_eq_sum_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  congr 1
  by_cases hacc : acc c (T c) = true
  · simp only [hacc, ↓reduceIte, true_and, Functor.map_map, Option.isSome_map]
    have hsupp : ∀ y ∈ support ((simulateQ (coins (S := ℕ) + counted T)
        (untilFail (roundAt idx (verB idx ver compat c (T c)) c (T c)))).run 1),
        (y.1.isSome = true) ↔
          (∀ i, roundOk T idx (verB idx ver compat c (T c)) c (T c) i = true) := by
      intro y hy
      rw [untilFail_isSome T _ (roundOk T idx (verB idx ver compat c (T c)) c (T c))
        (fun i s z hz => roundAt_isSome T idx _ c (T c) i s hz) 1 y hy]
      simp
    rw [prEvent_congr_of_support _ _ _ hsupp, prEvent_const_map]
  · simp only [hacc, Bool.false_eq_true, ↓reduceIte, false_and, map_pure]
    rw [prEvent_pure_prop]
    simp

/-- **(T′), success.** -/
theorem compatTable_success (ℓ : ℕ)
    (hc : ∀ i c, compat i c c = false ∧
      (Finset.univ.filter fun x => compat i c x = false).card ≤ ℓ)
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    {d : ℕ} (hd : PosMult T idx d) :
    Pr{let c ← $ᵗ (Fin P → Chal)}[acc c (T c) = true] -
        (d * P * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← compatTable T acc idx ver compat}[r.1.isSome] := by
  classical
  rw [tsub_le_iff_right, prEvent_acc_eq, prEvent_compatTable_isSome]
  set w := (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹
  let ok : (Fin P → Chal) → Fin m' → Bool := fun c i =>
    roundOk T idx (verB idx ver compat c (T c)) c (T c) i
  let B : Fin m' → Fin P → (Fin P → Chal) → Prop := fun i j c =>
    acc c (T c) = true ∧ idx i (T c) = some j ∧ ok c i = false
  have hpt : ∀ c, w * (if acc c (T c) = true then 1 else 0) ≤
      w * (if acc c (T c) = true ∧ ∀ i, ok c i = true then 1 else 0) +
        ∑ j, w * ∑ i, (if B i j c then 1 else 0) := by
    intro c
    by_cases hacc : acc c (T c) = true
    · by_cases hall : ∀ i, ok c i = true
      · simp [hacc, hall]
      · rw [not_forall] at hall
        obtain ⟨i, hi⟩ := hall
        obtain ⟨j, hj, -⟩ := hT c hacc i
        have hB : B i j c := ⟨hacc, hj, by simpa using hi⟩
        calc w * (if acc c (T c) = true then 1 else 0) = w * (if B i j c then 1 else 0) := by
              simp [hacc, hB]
          _ ≤ w * ∑ i, (if B i j c then 1 else 0) := by
              gcongr
              exact Finset.single_le_sum (f := fun i => if B i j c then (1 : ℝ≥0∞) else 0)
                (fun _ _ => zero_le) (Finset.mem_univ i)
          _ ≤ ∑ j, w * ∑ i, (if B i j c then 1 else 0) :=
              Finset.single_le_sum (f := fun j => w * ∑ i, if B i j c then (1 : ℝ≥0∞) else 0)
                (fun _ _ => zero_le) (Finset.mem_univ j)
          _ ≤ _ := le_add_self
    · simp [hacc]
  have hfail : ∀ j, ∑ c, w * ∑ i, (if B i j c then 1 else 0) ≤
      (d * ℓ : ℝ≥0∞) / Fintype.card Chal := fun j =>
    avg_fail_mult_ell (fun i c => goodSet T idx ver i j c) j
      (fun i c y => goodSet_update T idx ver i j c y) d ℓ (fun i => B i j)
      (fun i c hB => ⟨by simp [goodSet, goodX_centre T acc idx ver hT hB.1 hB.2.1],
        card_goodSet_le_of_not_roundOk T acc idx ver compat ℓ hT hB.1 hB.2.1 (hc i (c j)).1
          (hc i (c j)).2 hB.2.2⟩)
      (fun c => (Set.ncard_le_ncard fun i hi => by
        obtain ⟨x, hx⟩ := hi
        exact ⟨x, hx.2.1⟩).trans (hd j c))
  calc _ ≤ ∑ c, (w * (if acc c (T c) = true ∧ ∀ i, ok c i = true then 1 else 0) +
          ∑ j, w * ∑ i, (if B i j c then 1 else 0)) :=
        Finset.sum_le_sum fun c _ => hpt c
    _ = ∑ c, w * (if acc c (T c) = true ∧ ∀ i, ok c i = true then 1 else 0) +
          ∑ j, ∑ c, w * ∑ i, (if B i j c then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ (α := Fin P → Chal))]
    _ ≤ ∑ c, w * (if acc c (T c) = true ∧ ∀ i, ok c i = true then 1 else 0) +
          ∑ _j : Fin P, (d * ℓ : ℝ≥0∞) / Fintype.card Chal :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ => hfail j)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_div_assoc]
        congr 2
        ring

end Socket
