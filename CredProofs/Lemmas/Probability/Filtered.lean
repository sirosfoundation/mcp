import CredProofs.Lemmas.Primality
import CredProofs.Lemmas.Probability.Events
import CredProofs.Lemmas.Probability.Shuffled

/-! App. D.E. Resample accepted tapes privately without changing the public acceptance bit. -/
namespace CredProofs.Lemmas.Probability.Filtered
open OracleComp OracleSpec ENNReal MeasureTheory

private noncomputable def swapAccepted {A : Type} (p : A → Prop) : A × Subtype p ≃ A × Subtype p := by
  classical
  let swap : A × Subtype p → A × Subtype p := fun x =>
    if hx : p x.1 then (x.2.val, ⟨x.1, hx⟩) else x
  have h : Function.Involutive swap := by
    rintro ⟨a, b⟩
    by_cases ha : p a
    · simp [swap, ha, b.property]
    · simp [swap, ha]
  exact h.toPerm swap

/-- A raw uniform sample can be split into its acceptance bit and a fresh uniform sample on
the accepted set when that bit is true. The same continuation is run on rejection. -/
theorem uniformFilter_bind {A B : Type} [SampleableType A] (p : A → Prop) [DecidablePred p]
    [SampleableType (Subtype p)] (run : Subtype p → ProbComp B) (fallback : ProbComp B) :
    (($ᵗ A) >>= fun a => if h : p a then run ⟨a, h⟩ else fallback) =ᵈ
    (($ᵗ A) >>= fun a => if p a then ($ᵗ Subtype p) >>= run else fallback) := by
  let m : ProbComp (A × Subtype p) := $ᵗ (A × Subtype p)
  let original : A × Subtype p → ProbComp B := fun x =>
    if h : p x.1 then run ⟨x.1, h⟩ else fallback
  let split : A × Subtype p → ProbComp B := fun x =>
    if p x.1 then run x.2 else fallback
  have hswap (x : A × Subtype p) : original (swapAccepted p x) = split x := by
    obtain ⟨a, b⟩ := x
    by_cases ha : p a
    · simp [swapAccepted, Function.Involutive.toPerm, original, split, ha, b.property]
    · simp [swapAccepted, Function.Involutive.toPerm, original, split, ha]
  have hmain : (m >>= original) =ᵈ (m >>= split) := by
    have h := (EvalDistEq.bind_left
      (SampleableType.map_uniformSample_evalDistEq_of_bijective (swapAccepted p).bijective)
      original).symm
    simpa only [m, bind_map_left, hswap] using h
  have pair : (($ᵗ A) >>= fun a => ($ᵗ Subtype p) >>= fun b => pure (a, b)) =ᵈ m :=
    SampleableType.evalDistEq_uniformSample_pair_of_bijective (f := Prod.mk) Function.bijective_id
  have h₁ : (($ᵗ A) >>= fun a => if h : p a then run ⟨a, h⟩ else fallback) =ᵈ (m >>= original) := by
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_left pair original)
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right ($ᵗ A : ProbComp A) fun a => ?_
    exact (EvalDistEq.bind_const ($ᵗ Subtype p) _).symm
  have h₂ : (m >>= split) =ᵈ
      (($ᵗ A) >>= fun a => if p a then ($ᵗ Subtype p) >>= run else fallback) := by
    refine (EvalDistEq.bind_left pair split).symm.trans ?_
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right ($ᵗ A : ProbComp A) fun a => ?_
    by_cases ha : p a
    · simp only [split, ha, ite_true]
      exact EvalDistEq.rfl
    · simp only [split, ha, ite_false]
      exact EvalDistEq.bind_const _ _
  exact h₁.trans (hmain.trans h₂)

end CredProofs.Lemmas.Probability.Filtered
