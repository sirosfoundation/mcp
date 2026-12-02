-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Table.Core
import VCVio.OracleComp.Constructions.WithoutReplacement.Exchangeable

/-! # The first locally accepting replay

The good values in a nonempty replay pool are equiprobable as the first
retained local verification. The inclusive incompatible set also contains the
centre, which pays for the denominator's extra element when bounding failure.
-/

open OracleComp OracleSpec Rewinding ENNReal Star

namespace Socket.FirstAccepting

variable {Chal α : Type} [DecidableEq Chal] [Fintype Chal] {n m : ℕ}
  (T : (Fin n → Chal) → α) (acc : (Fin n → Chal) → α → Bool)
  (idx : Fin m → α → Option (Fin n)) (ver : Fin m → α → Chal → Bool)

/-- A locally good alternative in the pool is the first accepted replay with probability
the reciprocal of the number of good alternatives. The starting counter is arbitrary. -/
theorem poolRound_firstAccepted_eq (i : Fin m) (c : Fin n → Chal) (j : Fin n) (s : ℕ)
    {x : Chal} (hx : x ∈ pool (c j)) (hxg : goodX T idx ver i c j x = true) :
    Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (poolRound idx ver i c j)).run s}[
      ∃ a, z.1 = some (x, a)] = ((pool (c j)).countP (goodX T idx ver i c j) : ℝ≥0∞)⁻¹ := by
  let g := goodX T idx ver i c j
  let p := pool (c j)
  have hg : 1 ≤ p.countP g := List.countP_pos_iff.mpr ⟨x, hx, hxg⟩
  have hWitness : witness T idx ver i c j x = some (x, T (Function.update c j x)) := by
    unfold goodX at hxg
    unfold witness at hxg ⊢
    split_ifs at hxg ⊢ <;> simp_all
  have hEvents : ∀ d ∈ support (ProbComp.drawUntil g 1 p),
      (∃ a, (d.filterMap (witness T idx ver i c j)).head? = some (x, a)) ↔ x ∈ d := by
    intro d hd
    have hlen : (d.filterMap (witness T idx ver i c j)).length = 1 := by
      rw [List.length_filterMap_eq_countP]
      exact (ProbComp.countP_of_mem_support_drawUntil g p.length 1 p rfl d hd).trans
        (min_eq_left hg)
    obtain ⟨xa, hList⟩ := List.length_eq_one_iff.mp hlen
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨y, hy, hw⟩ := List.mem_filterMap.mp (List.mem_of_head? ha)
      unfold witness at hw
      split_ifs at hw
      injection hw with heq
      have hyx : y = x := congrArg Prod.fst heq
      exact hyx ▸ hy
    · intro hdₓ
      have hm : (x, T (Function.update c j x)) ∈ d.filterMap (witness T idx ver i c j) :=
        List.mem_filterMap.mpr ⟨x, hdₓ, hWitness⟩
      rw [hList, List.mem_singleton] at hm
      refine ⟨T (Function.update c j x), ?_⟩
      rw [hList, ← hm]
      rfl
  rw [poolRound_counted, prEvent_map, prEvent_congr_of_support _ _ _ hEvents]
  let : MeasurableSpace (List Chal) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  have h := ProbComp.evalDist_mem_drawUntil_mul_countP g 1 p (Finset.nodup_toList _) hx hxg
  rw [min_eq_left hg, Nat.cast_one] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left h

private theorem ratio_le_of_card {a b k : ℕ} (h0 : 0 < b) (ha : a ≤ b) (hk : a + 1 ≤ k) :
    (a : ℝ≥0∞) * (b : ℝ≥0∞)⁻¹ ≤ (k : ℝ≥0∞) / (b + 1 : ℕ) := by
  have hcross : a * (b + 1) ≤ k * b := by
    calc
      a * (b + 1) = a * b + a := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ a * b + b := Nat.add_le_add_left ha _
      _ = (a + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ k * b := Nat.mul_le_mul_right _ hk
  have hb : (0 : NNReal) < (b : NNReal) := by exact_mod_cast h0
  have hb' : (0 : NNReal) < ((b + 1 : ℕ) : NNReal) := by exact_mod_cast Nat.succ_pos b
  have h : (a : NNReal) / (b : NNReal) ≤ (k : NNReal) / (b + 1 : ℕ) :=
    (div_le_div_iff₀ hb hb').mpr (by exact_mod_cast hcross)
  rw [← div_eq_mul_inv]
  simpa [ENNReal.coe_div hb.ne', ENNReal.coe_div hb'.ne'] using ENNReal.coe_le_coe.mpr h

variable (compat : Fin m → Chal → Chal → Bool)

/-- The first local acceptance fails to yield a compatible replay with probability at most
`ℓ / |goodSet|`, where the `ℓ` bound includes the original centre. -/
theorem roundFailure_le {ℓ : ℕ} {i : Fin m} {c : Fin n → Chal} {j : Fin n}
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    (hacc : acc c (T c) = true) (hj : idx i (T c) = some j)
    (hcompat : compat i (c j) (c j) = false ∧
      (Finset.univ.filter fun x => compat i (c j) x = false).card ≤ ℓ) (s : ℕ) :
    Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (roundAt idx ver c (T c) i)).run s}[
      ¬ ∃ xa, z.1 = some xa ∧ compat i (c j) xa.1 = true] ≤
      (ℓ : ℝ≥0∞) / (goodSet T idx ver i j c).card := by
  let g := (pool (c j)).countP (goodX T idx ver i c j)
  let good := goodSet T idx ver i j c
  let bad := (good.erase (c j)).filter fun x => compat i (c j) x = false
  let allBad := Finset.univ.filter fun x => compat i (c j) x = false
  have hcGood := goodX_centre T acc idx ver hT hacc hj
  have hcMem : c j ∈ good := by simp [good, goodSet, hcGood]
  have hcard : g + 1 = good.card := countP_pool_add_one T idx ver i j c hcGood
  have hcBad : c j ∈ allBad := by simp [allBad, hcompat.1]
  have hBadSub : bad ⊆ allBad.erase (c j) := by
    intro x hx
    simp only [bad, Finset.mem_filter, Finset.mem_erase] at hx
    exact Finset.mem_erase.mpr ⟨hx.1.1, by simp [allBad, hx.2]⟩
  have hBadPlus : bad.card + 1 ≤ ℓ := by
    have hb := Finset.card_le_card hBadSub
    rw [Finset.card_erase_of_mem hcBad] at hb
    have hb₀ : 0 < allBad.card := Finset.card_pos.mpr ⟨_, hcBad⟩
    have hbℓ : allBad.card ≤ ℓ := hcompat.2
    omega
  rw [roundAt, hj]
  by_cases hg0 : g = 0
  · have hℓ : 1 ≤ ℓ := by omega
    have hGoodOne : good.card = 1 := by omega
    change _ ≤ (ℓ : ℝ≥0∞) / good.card
    rw [hGoodOne, Nat.cast_one, div_one]
    exact (prEvent_le_one _).trans (by exact_mod_cast hℓ)
  have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hg0
  let mx := (simulateQ (coins (S := ℕ) + counted T) (poolRound idx ver i c j)).run s
  have hEvent : ∀ z ∈ support mx, (¬ ∃ xa, z.1 = some xa ∧ compat i (c j) xa.1 = true) →
      ∃ x ∈ bad, ∃ a, z.1 = some (x, a) := by
    intro z hz hfail
    have hs := poolRound_isSome T idx ver i c j hz
    have hSome : z.1.isSome = true := hs.trans (decide_eq_true hg1)
    obtain ⟨⟨x, a⟩, hxa⟩ := Option.isSome_iff_exists.mp hSome
    obtain ⟨hx, rfl, hidx, hver⟩ := poolRound_sound T idx ver i c j hz hxa
    have hxGood : goodX T idx ver i c j x = true := by simp [goodX, witness, hidx, hver]
    have hxBad : compat i (c j) x = false := Bool.eq_false_iff.mpr fun h => hfail ⟨_, hxa, h⟩
    exact ⟨x, by simp [bad, good, goodSet, hx, hxGood, hxBad], _, hxa⟩
  have hEach : ∀ x ∈ bad, Pr{let z ← mx}[∃ a, z.1 = some (x, a)] ≤ (g : ℝ≥0∞)⁻¹ := by
    intro x hx
    have hxb : x ≠ c j ∧ goodX T idx ver i c j x = true := by
      simpa only [bad, good, goodSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        using (Finset.mem_filter.mp hx).1
    exact le_of_eq (poolRound_firstAccepted_eq T idx ver i c j s (mem_pool.mpr hxb.1) hxb.2)
  have hBadCount : bad.card ≤ g := by
    have h := Finset.card_le_card (Finset.filter_subset (fun x => compat i (c j) x = false) (good.erase (c j)))
    rwa [Finset.card_erase_of_mem hcMem, ← hcard, Nat.add_sub_cancel] at h
  change Pr{let z ← mx}[¬ ∃ xa, z.1 = some xa ∧ compat i (c j) xa.1 = true] ≤
    (ℓ : ℝ≥0∞) / good.card
  rw [← hcard]
  exact (prEvent_mono_of_support _ _ _ hEvent).trans
    ((prEvent_exists_finset_le_card_mul bad mx _ hEach).trans (ratio_le_of_card hg1 hBadCount hBadPlus))

end Socket.FirstAccepting
