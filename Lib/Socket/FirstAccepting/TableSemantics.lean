-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.FirstAccepting.Frozen
import StarSharp.Cost

namespace Socket.FirstAccepting

open OracleComp OracleSpec ENNReal Rewinding Star

variable {m n : ℕ} {Chal α : Type}
variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
variable (T : (Fin n → Chal) → α) (acc : (Fin n → Chal) → α → Bool)
variable (idx : Fin m → α → Option (Fin n)) (ver : Fin m → α → Chal → Bool)
variable (compat : Fin m → Chal → Chal → Bool)

/-- The only change to a counted `starCore` run is a pure filter on its returned trace. -/
theorem table_map :
    table T acc idx ver compat =
      (fun z => (z.1.filter (keep idx compat), z.2)) <$>
        (simulateQ (coins (S := ℕ) + counted T) (starCore acc idx ver)).run 0 := by
  rw [table, core, simulateQ_map, StateT.run_map]

/-- The postfilter preserves the complete-run count, including on rejected traces. -/
theorem table_count_eq :
    Prod.snd <$> table T acc idx ver compat =
      Prod.snd <$> tableStar T acc idx ver := by
  rw [table_map, tableStar, Functor.map_map, Functor.map_map]

/-- The postfiltered algorithm has the original sharp Star bound on complete runs. -/
theorem table_cost
    (hT : ∀ c, acc c (T c) = true →
      ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    {d : ℕ} (hd : PosMult T idx d) :
    expRuns (table T acc idx ver compat) ≤ 1 + (d * n : ℝ≥0∞) := by
  have he : expRuns (table T acc idx ver compat) = expRuns (tableStar T acc idx ver) := by
    unfold expRuns
    rw [table_count_eq T acc idx ver compat]
  rw [he]
  exact tableStar_cost_sharp T acc idx ver hT hd

/-- A retained trace has the original Star shape, plus actual compatibility at every position. -/
theorem table_shape {r : Trace m n Chal α} {k : ℕ}
    (hr : (some r, k) ∈ support (table T acc idx ver compat)) :
    r.2.1 = T r.1 ∧ acc r.1 r.2.1 = true ∧ ∀ i, ∃ j,
      idx i r.2.1 = some j ∧ (r.2.2 i).1 ≠ r.1 j ∧ compat i (r.1 j) (r.2.2 i).1 = true ∧
      (r.2.2 i).2 = T (Function.update r.1 j (r.2.2 i).1) ∧
      idx i (r.2.2 i).2 = some j ∧ ver i (r.2.2 i).2 (r.2.2 i).1 = true := by
  rw [table_map, support_map, Set.mem_image] at hr
  obtain ⟨z, hz, he⟩ := hr
  cases hopt : z.1 with
  | none => simp [hopt] at he
  | some raw =>
      by_cases hkeep : keep idx compat raw = true
      · simp only [hopt, Option.filter_some, hkeep, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at he
        obtain ⟨rfl, _⟩ := he
        obtain ⟨hb, ha, hi⟩ := run_starCore_shape T acc idx ver hz hopt
        simp only [keep, List.all_eq_true, List.mem_finRange, forall_const] at hkeep
        refine ⟨hb, hb ▸ ha, fun i => ?_⟩
        obtain ⟨j, hj, hne, hval, hidx, hver⟩ := hi i
        have hj' : idx i raw.2.1 = some j := hb ▸ hj
        have hc := hkeep i
        rw [hj'] at hc
        exact ⟨j, hj', hne, hc, hval, hidx, hver⟩
      · simp [hopt, Option.filter_some, hkeep] at he

/-- Assemble the frozen table statement from its winning-probability bound, exact count
preservation, and retained-output shape. -/
theorem table_of_success
    (hwin : ∀ (m n d ℓ : ℕ) {α : Type} (T : (Fin n → Chal) → α)
      (acc : (Fin n → Chal) → α → Bool) (idx : Fin m → α → Option (Fin n))
      (ver : Fin m → α → Chal → Bool) (compat : Fin m → Chal → Chal → Bool) (W : α → Prop),
      (∀ i c, compat i c c = false ∧ (Finset.univ.filter fun x => compat i c x = false).card ≤ ℓ) →
      (∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true) →
      PosMult T idx d →
      Pr{let c ← $ᵗ (Fin n → Chal)}[acc c (T c) = true ∧ W (T c)] -
          (d * n * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
        Pr{let z ← (table T acc idx ver compat)}[∃ r, z.1 = some r ∧ W r.2.1]) :
    tableStatement (Chal := Chal) := by
  intro m n d ℓ α T acc idx ver compat W hc hT hd
  refine ⟨hwin m n d ℓ T acc idx ver compat W hc hT hd, table_cost T acc idx ver compat hT hd,
    fun r k hr => ?_⟩
  obtain ⟨hb, ha, hs⟩ := table_shape T acc idx ver compat hr
  exact ⟨hb, ha, fun i => (hs i).imp fun j h => ⟨h.1, h.2.2⟩⟩

end Socket.FirstAccepting
