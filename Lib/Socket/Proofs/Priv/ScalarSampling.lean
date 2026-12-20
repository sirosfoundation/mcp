-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.Stat

/-!
# Bias of reducing a uniform word to a scalar

Split the word space into complete rows of residues and one partial row. Couple the reduction
with an exact scalar draw by exchanging the residue in each complete row with an independent
uniform scalar. The outputs can differ only on the partial row. This is the single-draw bound
for the A.6.2.1 sampler with independent uniform input octets.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

private abbrev Rows (W r : ℕ) := (Fin (W / r) × Fin r) ⊕ Fin (W % r)

private def wordRows (W r : ℕ) : Rows W r ≃ Fin W :=
  ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (by simpa only [Nat.mul_comm] using Nat.div_add_mod W r))

/-- The reduction used after reading the unsigned random word. -/
def wordResidue {W r : ℕ} [NeZero r] (w : Fin W) : Fin r :=
  ⟨w.val % r, Nat.mod_lt _ (NeZero.pos _)⟩

private theorem wordResidue_row {W r : ℕ} [NeZero r] (q : Fin (W / r)) (v : Fin r) :
    wordResidue (wordRows W r (.inl (q, v))) = v := by
  apply Fin.ext
  change (v.val + r * q.val) % r = v.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]

private def swapRow (W r : ℕ) : Rows W r × Fin r ≃ Rows W r × Fin r where
  toFun
    | (.inl (q, v), t) => (.inl (q, t), v)
    | (.inr i, t) => (.inr i, t)
  invFun
    | (.inl (q, v), t) => (.inl (q, t), v)
    | (.inr i, t) => (.inr i, t)
  left_inv := by rintro ⟨⟨q, v⟩ | i, t⟩ <;> rfl
  right_inv := by rintro ⟨⟨q, v⟩ | i, t⟩ <;> rfl

private def partialRow (W r : ℕ) : {x : Rows W r // x.isRight = true} ≃ Fin (W % r) where
  toFun
    | ⟨.inr i, _⟩ => i
    | ⟨.inl _, h⟩ => by cases h
  invFun i := ⟨.inr i, rfl⟩
  left_inv := by rintro ⟨x, h⟩; cases x with | inl _ => cases h | inr _ => rfl
  right_inv _ := rfl

/-- A uniform word reduced modulo `r` has total variation at most the fraction of words in the
incomplete final row. This includes the case where the word space divides exactly into rows. -/
theorem wordResidue_tv (W r : ℕ) [NeZero W] [NeZero r] :
    let : MeasurableSpace (Fin r) := ⊤
    measureETVDist (wordResidue <$> ($ᵗ Fin W : ProbComp (Fin W))) ($ᵗ Fin r : ProbComp (Fin r)) ≤
      (W % r : ℕ) / (W : ℝ≥0∞) := by
  let : MeasurableSpace (Fin r) := ⊤
  let : SampleableType (Rows W r) := SampleableType.ofEquiv (wordRows W r).symm
  let X := Rows W r × Fin r
  let : MeasurableSpace X := ⊤
  let mx : ProbComp X := $ᵗ X
  let f : X → Fin r := fun x => wordResidue (wordRows W r x.1)
  let g : X → Fin r := fun x => (swapRow W r x).2
  let bad : Set X := {x | x.1.isRight = true}
  have law₁ : (f <$> mx) =ᵈ (wordResidue <$> ($ᵗ Fin W : ProbComp (Fin W))) := by
    have fst : (Prod.fst <$> mx) =ᵈ ($ᵗ Rows W r : ProbComp (Rows W r)) := by
      refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
      rw [prEvent_map]
      exact SampleableType.prEvent_uniformSample_fst p
    have hw := SampleableType.map_uniformSample_evalDistEq_of_bijective (wordRows W r).bijective
    simpa only [f, ← comp_map, Function.comp_def] using EvalDistEq.map (EvalDistEq.map fst _ |>.trans hw)
      (wordResidue (r := r))
  have law₂ : (g <$> mx) =ᵈ ($ᵗ Fin r : ProbComp (Fin r)) := by
    have snd : (Prod.snd <$> mx) =ᵈ ($ᵗ Fin r : ProbComp (Fin r)) := by
      refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
      rw [prEvent_map]
      refine (SampleableType.prEvent_uniformSample_equiv (Equiv.prodComm (Fin r) (Rows W r))
        (fun x => p x.2)).symm.trans ?_
      exact SampleableType.prEvent_uniformSample_fst p
    have hswap : (swapRow W r <$> mx) =ᵈ mx :=
      SampleableType.map_uniformSample_evalDistEq_of_bijective (swapRow W r).bijective
    simpa only [g, ← comp_map, Function.comp_def] using (EvalDistEq.map hswap Prod.snd).trans snd
  have agree (x : X) (hx : x ∉ bad) : f x = g x := by
    obtain ⟨⟨q, v⟩ | i, t⟩ := x
    · exact wordResidue_row q v
    · exact (hx rfl).elim
  have near := measureETVDist_bind_bind_le_of_bad mx (pure ∘ f) (pure ∘ g)
    Measurable.of_discrete Measurable.of_discrete (bad := bad) MeasurableSet.of_discrete 0
    (Filter.Eventually.of_forall fun x hx => by rw [Function.comp_apply, Function.comp_apply,
      agree x hx, measureETVDist_self])
  rw [← map_eq_bind_pure_comp, ← map_eq_bind_pure_comp, zero_mul, add_zero,
    measureETVDist_congr law₁ law₂] at near
  refine near.trans (le_of_eq ?_)
  have hcard : (Finset.univ.filter fun x : Rows W r => x.isRight = true).card = W % r := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (partialRow W r)).trans (Fintype.card_fin _)
  change 𝒟[mx] {x | x.1.isRight = true} = _
  rw [← prEvent_eq_evalDist mx (fun x => x.1.isRight = true) Measurable.of_discrete]
  calc
    _ = Pr{let x ← $ᵗ Rows W r}[x.isRight = true] :=
      SampleableType.prEvent_uniformSample_fst (β := Fin r) (fun x : Rows W r => x.isRight = true)
    _ = _ := by
      rw [SampleableType.prEvent_uniformSample, hcard, Fintype.card_congr (wordRows W r), Fintype.card_fin]

set_option exponentiation.threshold 512 in
/-- The 48-octet sampler has distance at most `2⁻¹²⁸` per scalar for a modulus of at most
256 bits, including the BLS12-381 scalar field order. -/
theorem wordResidue_48octets_tv (r : ℕ) [NeZero r] (hr : r ≤ 2 ^ 256) :
    letI : MeasurableSpace (Fin r) := ⊤
    measureETVDist (wordResidue <$> ($ᵗ Fin (2 ^ 384) : ProbComp (Fin (2 ^ 384))))
      ($ᵗ Fin r : ProbComp (Fin r)) ≤ (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Fin r) := ⊤
  refine (wordResidue_tv (2 ^ 384) r).trans ?_
  calc
    _ ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞) / ((2 ^ 384 : ℕ) : ℝ≥0∞) := by
      refine ENNReal.div_le_div_right ?_ _
      exact_mod_cast (Nat.le_of_lt (Nat.mod_lt (2 ^ 384) (NeZero.pos r))).trans hr
    _ = _ := by
      have hp : (2 : ℝ≥0∞) ^ 384 = 2 ^ 128 * 2 ^ 256 := by rw [← pow_add]
      have hc : ((2 : ℝ≥0∞) ^ 256)⁻¹ * 2 ^ 256 = 1 := by
        rw [← ENNReal.div_eq_inv_mul, ENNReal.div_self (by positivity) (by simp)]
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hp, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (.inl (by positivity)) (.inl (by simp)), mul_assoc, hc, mul_one]

private theorem replicate_tv {A : Type} (x y : ProbComp A) (ε : ℝ≥0∞)
    (h : letI : MeasurableSpace A := ⊤; measureETVDist x y ≤ ε) (n : ℕ) :
    letI : MeasurableSpace (List A) := ⊤
    measureETVDist (OracleComp.replicate n x) (OracleComp.replicate n y) ≤ n * ε := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (List A) := ⊤
  induction n with
  | zero => simp [OracleComp.replicate_zero, measureETVDist_self]
  | succ n ih =>
    rw [OracleComp.replicate_succ_bind, OracleComp.replicate_succ_bind]
    refine (measureETVDist_bind_bind_le_add_lintegral _ _ _ _ Measurable.of_discrete
      Measurable.of_discrete (fun _ => n * ε) (ae_of_all _ fun a => ?_)).trans ?_
    · simp only [bind_pure_comp]
      exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ih
    · rw [lintegral_const, Nat.cast_succ, add_mul, one_mul, add_comm (n * ε)]
      exact add_le_add h (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))

set_option exponentiation.threshold 512 in
/-- Each of the independently sampled 48-octet words contributes at most one per-scalar term,
and a common randomized continuation consumes the entire tape without increasing that bound. -/
theorem wordResidue_48octetTape_tv {Out : Type} (r : ℕ) [NeZero r] (hr : r ≤ 2 ^ 256)
    (n : ℕ) (run : List (Fin r) → ProbComp Out) :
    letI : MeasurableSpace Out := ⊤
    measureETVDist
      (OracleComp.replicate n (wordResidue <$> ($ᵗ Fin (2 ^ 384) : ProbComp (Fin (2 ^ 384)))) >>= run)
      (OracleComp.replicate n ($ᵗ Fin r : ProbComp (Fin r)) >>= run) ≤ n * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace Out := ⊤
  let : MeasurableSpace (List (Fin r)) := ⊤
  exact (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans
    (replicate_tv _ _ _ (wordResidue_48octets_tv r hr) n)

end Socket
