import CredProofs.Theory.Trees.Node

/-! App. D.C. Expected lookup counts through a randomized child. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding MeasureTheory ENNReal

namespace Socket

open CredProofs.Model.Trees.Star

/-- Adding a continuation after an optional result charges its two expected costs with the
probabilities of the two branches. The starting counter is charged once. -/
theorem expectedCalls_bind_option {W Y : Type}
    (mx : ProbComp (Option W × ℕ)) (f : Option W × ℕ → ProbComp (Y × ℕ))
    (yes no : ℝ≥0∞)
    (hf : ∀ z, expectedCalls (f z) = (z.2 : ℝ≥0∞) + (if z.1.isSome then yes else no)) :
    expectedCalls (mx >>= f) = expectedCalls mx +
      Pr{let z ← mx}[z.1.isSome] * yes + Pr{let z ← mx}[¬ z.1.isSome] * no := by
  classical
  let : MeasurableSpace (Option W × ℕ) := ⊤
  let A : Set (Option W × ℕ) := {z | z.1.isSome}
  let B : Set (Option W × ℕ) := {z | ¬ z.1.isSome}
  have hsplit (z : Option W × ℕ) :
      (if z.1.isSome then yes else no) =
        A.indicator (fun _ => yes) z + B.indicator (fun _ => no) z := by
    rcases z with ⟨_ | a, k⟩ <;> simp [A, B, Set.indicator]
  have hcost : (∫⁻ z, (z.2 : ℝ≥0∞) ∂𝒟[mx]) = expectedCalls mx := by
    rw [expectedCalls_eq_lintegral_counter, lintegral_evalDist_map_of_discrete]
  rw [expectedCalls_bind]
  simp_rw [hf, hsplit]
  rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete,
    lintegral_indicator_const MeasurableSet.of_discrete,
    lintegral_indicator_const MeasurableSet.of_discrete,
    prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  rw [hcost]
  unfold A B
  ring

/-- A counted computation started at `s` has the same output law. -/
theorem counted_prEvent_start {Q α β : Type} (T : Q → α)
    (alg : OracleComp (unifSpec + rerunSpec Q α) β) (s : ℕ) (p : β → Prop) :
    Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) alg).run s}[p z.1] =
      Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) alg).run 0}[p z.1] := by
  conv_lhs => rw [← Nat.zero_add s, counted_run_add T _ 0 s, prEvent_map]

/-- A counted computation charges its initial counter in addition to its own costs. -/
theorem expectedCalls_counted_start {Q α β : Type} (T : Q → α)
    (alg : OracleComp (unifSpec + rerunSpec Q α) β) (s : ℕ) :
    expectedCalls ((simulateQ (coins (S := ℕ) + counted T) alg).run s) =
      (s : ℝ≥0∞) + expectedCalls ((simulateQ (coins (S := ℕ) + counted T) alg).run 0) := by
  conv_lhs => rw [← Nat.zero_add s, counted_run_add T _ 0 s, expectedCalls_shift, add_comm]

end Socket

end CredProofs.Model.Trees
