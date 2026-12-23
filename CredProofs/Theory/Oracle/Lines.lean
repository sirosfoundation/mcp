import CredProofs.Theory.Trees.Counting
import CredProofs.Lemmas.Probability.Shuffled

/-! §V.B. Charge only roles that can occur at a position with all other replies fixed. -/
namespace CredProofs.Theory.Oracle.Lines
open OracleComp ENNReal Model Primitives

open Model.Trees.Star MeasureTheory ProbabilityTheory

theorem ratio_le_of_card {a b k : ℕ} (h0 : 0 < b) (ha : a ≤ b) (hk : a + 1 ≤ k) :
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

variable {Chal : Type} [Fintype Chal] {P m' : ℕ}

/-- A filtered `univ` counts the set it describes. -/
theorem card_filter_univ_eq_ncard {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = {i | p i}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext
  simp

theorem avg_le_of_mul_le [Nonempty Chal] (S M : ℝ≥0∞) (h : (Fintype.card Chal : ℝ≥0∞) * S ≤ M) :
    S ≤ M / Fintype.card Chal := by
  have hN : (Fintype.card Chal : ℝ≥0∞) ≠ 0 := by simp
  rw [ENNReal.le_div_iff_mul_le (Or.inl hN) (Or.inl (by simp)), mul_comm]
  exact h

section fibre
variable (G : (Fin P → Chal) → Finset Chal) (j : Fin P)
  (hG : ∀ c y, G (Function.update c j y) = G c)
include hG

/-- **One proof, one fibre, cost**: the weights `N / |G|` add up to at most `N`. -/
theorem fibre_cost_le (J : (Fin P → Chal) → Prop) [DecidablePred J]
    (hJ : ∀ c, J c → c j ∈ G c) (c : Fin P → Chal)
    [Decidable (∃ x, J (Function.update c j x))] :
    ∑ x, (if J (Function.update c j x) then
        (Fintype.card Chal : ℝ≥0∞) / (G (Function.update c j x)).card else 0) ≤
      if ∃ x, J (Function.update c j x) then (Fintype.card Chal : ℝ≥0∞) else 0 := by
  classical
  split_ifs with h
  · simp only [hG]
    calc ∑ x, (if J (Function.update c j x) then (Fintype.card Chal : ℝ≥0∞) / (G c).card
          else 0)
        ≤ ∑ x, (if x ∈ G c then (Fintype.card Chal : ℝ≥0∞) / (G c).card else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : J (Function.update c j x)
          · have := hJ _ hx
            rw [hG, Function.update_self] at this
            simp [hx, this]
          · simp [hx]
      _ = (G c).card * ((Fintype.card Chal : ℝ≥0∞) / (G c).card) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          simp
      _ ≤ Fintype.card Chal := ENNReal.mul_div_le
  · simp only [not_exists] at h
    simp [h]

end fibre

variable (G : Fin m' → (Fin P → Chal) → Finset Chal) (j : Fin P)
  (hG : ∀ i c y, G i (Function.update c j y) = G i c) (d : ℕ)
include hG

/-- **Cost, summed over the proofs**: at most `d · N` per fibre. -/
theorem sum_cost_mult_le (J : Fin m' → (Fin P → Chal) → Prop) [∀ i, DecidablePred (J i)]
    (hJ : ∀ i c, J i c → c j ∈ G i c)
    (hd : ∀ c, {i | ∃ x, J i (Function.update c j x)}.ncard ≤ d) :
    (Fintype.card Chal : ℝ≥0∞) *
        ∑ c, ∑ i, (if J i c then (Fintype.card Chal : ℝ≥0∞) / (G i c).card else 0) ≤
      ∑ _c : Fin P → Chal, ((d : ℝ≥0∞) * Fintype.card Chal) := by
  classical
  rw [← sum_sum_update j]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.sum_comm]
  calc ∑ i, ∑ x, (if J i (Function.update c j x) then
          (Fintype.card Chal : ℝ≥0∞) / (G i (Function.update c j x)).card else 0)
      ≤ ∑ i, (if ∃ x, J i (Function.update c j x) then (Fintype.card Chal : ℝ≥0∞) else 0) :=
        Finset.sum_le_sum fun i _ => fibre_cost_le (G i) j (hG i) (J i) (hJ i) c
    _ = ((Finset.univ.filter fun i => ∃ x, J i (Function.update c j x)).card : ℝ≥0∞) *
          Fintype.card Chal := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ d * Fintype.card Chal := by
        rw [card_filter_univ_eq_ncard]
        gcongr
        exact_mod_cast hd c

/-- **Cost weight, summed over the proofs**: at most `d` per position. -/
theorem avg_cost_mult_le [Nonempty Chal] (J : Fin m' → (Fin P → Chal) → Prop)
    [∀ i, DecidablePred (J i)] (hJ : ∀ i c, J i c → c j ∈ G i c)
    (hd : ∀ c, {i | ∃ x, J i (Function.update c j x)}.ncard ≤ d) :
    ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ *
        ∑ i, (if J i c then (Fintype.card Chal : ℝ≥0∞) / (G i c).card else 0) ≤ d := by
  have h := avg_le_of_mul_le _ _ (sum_cost_mult_le G j hG d J hJ hd)
  rw [← Finset.mul_sum]
  have hM : (∑ _c : Fin P → Chal, ((d : ℝ≥0∞) * Fintype.card Chal)) =
      Fintype.card (Fin P → Chal) * d * Fintype.card Chal := by simp [mul_assoc]
  rw [hM, ENNReal.mul_div_cancel_right (by simp) (by simp)] at h
  calc _ ≤ (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ * (Fintype.card (Fin P → Chal) * d) := by
        gcongr
    _ = d := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]


theorem scaled [Nonempty Chal] (k : ℕ) (J : Fin m' → (Fin P → Chal) → Prop)
    [∀ i, DecidablePred (J i)] (hJ : ∀ i c, J i c → c j ∈ G i c)
    (hd : ∀ c, {i | ∃ x, J i (Function.update c j x)}.ncard ≤ d) :
    ∑ c, (Fintype.card (Fin P → Chal) : Cost)⁻¹ *
        ∑ i, (if J i c then (k : Cost) / (G i c).card else 0) ≤
          d * ((k : Cost) / Fintype.card Chal) := by
  have h := avg_cost_mult_le G j hG d J hJ hd
  let scale := (k : Cost) / Fintype.card Chal
  have hscale : scale * (Fintype.card Chal : Cost) = k := by
    exact ENNReal.div_mul_cancel (by simp) (by simp)
  have term (c : Fin P → Chal) (i : Fin m') :
      (if J i c then (k : Cost) / (G i c).card else 0) =
      scale * (if J i c then (Fintype.card Chal : Cost) / (G i c).card else 0) := by
    by_cases hj : J i c <;> simp only [hj, ↓reduceIte, mul_zero]
    rw [← mul_div_assoc, hscale]
  simp_rw [term]
  rw [← Finset.mul_sum] at h
  simp only [← Finset.mul_sum]
  rw [mul_left_comm _ scale]
  exact (mul_le_mul_right h _).trans_eq (mul_comm _ _)

omit hG in
theorem words (draw : Law Chal)
    (law : ∀ a, probability draw (· = a) = (Fintype.card Chal : Cost)⁻¹)
    (w : Fin P → Chal) :
    probability (ProbComp.sampleIID P draw) (· = w) =
      (Fintype.card (Fin P → Chal) : Cost)⁻¹ := by
  let : MeasurableSpace Chal := ⊤
  have eq : 𝒟[draw] = uniformOn Set.univ := by
    refine Measure.ext_of_singleton fun a => ?_
    have h := law a
    unfold probability at h
    rw [prEvent_eq_evalDist_of_discrete] at h
    rw [uniformOn_univ_apply_singleton]
    exact h
  unfold probability ProbComp.sampleIID
  rw [prEvent_eq_evalDist_of_discrete,evalDist_mOfFn_const_uniform _ _ eq]
  exact uniformOn_univ_apply_singleton w

end CredProofs.Theory.Oracle.Lines
