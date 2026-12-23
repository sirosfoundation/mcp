import CredProofs.Paper.Generic.Transfer
import CredProofs.Paper.Generic.AppendixD
import CredProofs.Theory.Composition.Attachment
import CredProofs.Theory.Reuse.Views

/-! §VI.C and Appendix D. A new core can contribute failures only on retained successes. -/
namespace CredProofs.Theory.Reuse.Failure
open OracleComp ENNReal Model Model.Installation Primitives

open CredProofs.Theory.Composition Lemmas.Probability.Bind MeasureTheory

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L}

theorem split_at_predicate_failure : Paper.Lem.split := by
  intro c I L N f a s k x w ok
  unfold Installation.failure predicateFailure additional probability
  rw [prEvent_map,prEvent_eq_prEvent_and_add_prEvent_and_not _ _
    (fun z => f.rejects s.members x.2 (s.retain z))]
  refine congrArg₂ (· + ·) (prEvent_congr _ _ _ ?_) (prEvent_congr _ _ _ ?_)
  · intro z
    exact ⟨And.right,fun bad => ⟨fun pass => bad pass.2.2,bad⟩⟩
  · intro z
    exact ⟨fun h => ⟨h.2, fun pass => h.1 ⟨ok.1,pass,not_not.mp h.2⟩⟩,
      fun h => ⟨fun pass => h.2 pass.2.1,h.1⟩⟩

theorem retained_le (s : Installation f a) k x w :
    s.predicateFailure x w ≤ s.failure k x w := by
  unfold predicateFailure probability
  rw [prEvent_map]
  exact prEvent_mono _ _ _ fun _ bad pass => bad pass.2.2

theorem total_le (s : Installation f a) k x w (ok : s.eligible k x w) :
    s.failure k x w ≤ s.predicateFailure x w + s.headFailure k x w := by
  rw [split_at_predicate_failure s k x w ok]
  exact add_le_add le_rfl (prob_mono _ (fun _ _ h => h.2))

theorem reliability_of_covered_projections : Paper.Transfer.reliability := by
  intro c L N f ms old new F μ δ earlier cover head
  rintro k ⟨i,q⟩ w ok
  let y : new.Input q := ⟨i,k,w⟩
  obtain ⟨x,yes,gap⟩ := cover q y ok
  refine (total_le _ _ _ _ ok).trans (add_le_add ?_ (head q y ok))
  let : MeasurableSpace (f.Retained ms) := ⊤
  exact (prEvent_le_prEvent_add_measureETVDist
    (new.kept y) (old.kept x) (f.rejects ms q) Measurable.of_discrete).trans
      (add_le_add ((retained_le old.installation x.key _ _).trans (earlier _ _ _ yes)) gap)

private theorem factor {U B : Type} (p : ProbComp U) (f : U → ProbComp B)
    (test pass : B → Prop) (δ : ℝ≥0∞)
    (bound : ∀ x ∈ support p, Pr{let t ← f x}[test t] ≤ Pr{let t ← f x}[pass t] * δ) :
    Pr{let t ← p >>= f}[test t] ≤ Pr{let t ← p >>= f}[pass t] * δ := by
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  rw [mul_assoc]
  by_cases hx : x ∈ support p
  · exact mul_le_mul' le_rfl (bound x hx)
  · have zero := not_not.mp (mt (mem_support_iff_prEvent_ne_zero p x).mpr hx)
    simp only [zero,zero_mul,le_refl]

theorem additional_on_retained_success (s : Installation f a) k x w δ
    (h : s.fixedFailure k x w δ) :
    s.additional k x w ≤ (1 - s.predicateFailure x w) * δ := by
  unfold additional predicateFailure probability
  rw [prEvent_map,← prEvent_not_eq_one_sub]
  rw [(Views.real_paired s x w).prEvent_eq,(Views.real_paired s x w).prEvent_eq]
  refine factor c.setup _ _ _ δ fun u hu => ?_
  refine factor (c.tape N) _ _ _ δ fun ρ hρ => ?_
  refine factor (Views.predicates s x w u ρ) _ _ _ δ fun r _ => ?_
  let z : f.Retained s.members := (u,commitments u x.2 w.messages ρ,r)
  let law := Views.actual s x w u ρ
  have e : (do let b ← law; pure (Views.putCore s z b)) = Views.putCore s z <$> law := by
    simp only [map_eq_bind_pure_comp,Function.comp_def]
  change probability (do let v ← law; pure (Views.putCore s z v)) _ ≤
    probability (do let v ← law; pure (Views.putCore s z v)) _ * δ
  unfold probability
  rw [e,prEvent_map,prEvent_map]
  by_cases pass : f.rejects s.members x.2 z
  · simp only [retain,Views.putCore,z] at pass ⊢
    simp only [pass,not_true_eq_false,false_and,prEvent_false,zero_mul,le_refl]
  · have one : Pr{let _ ← law}[True] = 1 := by
      rw [← not_false_eq_true,prEvent_not_eq_one_sub,prEvent_false,tsub_zero]
    simp only [retain,Views.putCore,z] at pass ⊢
    simp only [pass,not_false_eq_true,true_and,one,one_mul]
    exact h u ρ hu hρ

theorem conditional_failure_of_covered_success : Paper.Cor.fail := by
  intro c L N f ms old new F μ δ hd earlier cover safe
  dsimp only
  rintro k ⟨i,q⟩ w yes
  let y : new.Input q := ⟨i,k,w⟩
  obtain ⟨x,ok,gap⟩ := cover q y yes
  have bound : new.installation.predicateFailure (i,q) w ≤ min 1 (F+μ) :=
    le_min (prEvent_le_one _) (gap.trans (add_le_add
      ((retained_le _ x.key _ _).trans (earlier _ _ _ ok)) le_rfl))
  rw [split_at_predicate_failure _ _ _ _ yes]
  exact (add_le_add le_rfl (additional_on_retained_success _ _ _ _ δ
    (safe q y yes))).trans (Attachment.grow bound (min_le_left _ _) hd)

end CredProofs.Theory.Reuse.Failure
