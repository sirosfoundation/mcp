import CredProofs.Foundations.Law
import CredProofs.Lemmas.Probability.Variation

/-! §IV.D–E. Distance is calculated on all observable outcomes. -/
namespace CredProofs.Lemmas.Probability.Distance
open OracleComp OracleSpec ENNReal MeasureTheory

theorem distance_self {A : Type} (p : ProbComp A) : distance p p = 0 := by
  let : MeasurableSpace A := ⊤
  exact measureETVDist_self p

theorem distance_map {A B : Type} (h : A → B) (p q : ProbComp A) :
    distance (h <$> p) (h <$> q) ≤ distance p q := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  exact measureETVDist_map_le _ _ _ Measurable.of_discrete

theorem distance_bind_le_add_of_uniform_bound {A B : Type} (p q : ProbComp A) (f g : A → ProbComp B)
    {a b : ℝ≥0∞} (first : distance p q ≤ a)
    (next : ∀ x, distance (f x) (g x) ≤ b) :
    distance (p >>= f) (q >>= g) ≤ a + b := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  apply (measureETVDist_triangle _ (q >>= f) _).trans
  refine add_le_add ((measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans first) ?_
  have h := measureETVDist_bind_bind_le_lintegral q f g Measurable.of_discrete Measurable.of_discrete
    (fun _ => b) (ae_evalDist_of_forall_mem_support q (fun x _ => next x))
  simpa using h

theorem distance_bind_le_of_common_kernel {A B : Type} (p q : ProbComp A) (observe : A → ProbComp B) :
    distance (p >>= observe) (q >>= observe) ≤ distance p q := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  exact measureETVDist_bind_le p q observe Measurable.of_discrete

theorem distance_bind_le_on_support {A B : Type} (p : Law A) (f g : A → Law B)
    {b : Cost} (h : ∀ x, possible p x → distance (f x) (g x) ≤ b) :
    distance (p >>= f) (p >>= g) ≤ b := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  have H := measureETVDist_bind_bind_le_lintegral p f g Measurable.of_discrete Measurable.of_discrete
    (fun _ => b) (ae_evalDist_of_forall_mem_support p h)
  change measureETVDist (p >>= f) (p >>= g) ≤ b
  simpa using H

theorem distance_congr {A : Type} {p q p' q' : Law A}
    (hp : sameLaw p p') (hq : sameLaw q q') : distance p q = distance p' q' := by
  let : MeasurableSpace A := ⊤
  unfold distance measureETVDist
  rw [EvalDistEq.evalDist_eq hp, EvalDistEq.evalDist_eq hq]

theorem triangle {A : Type} (p q r : Law A) :
    distance p r ≤ distance p q + distance q r := by
  let : MeasurableSpace A := ⊤
  exact measureETVDist_triangle _ _ _

theorem symmetry {A : Type} (p q : Law A) : distance p q = distance q p := by
  let : MeasurableSpace A := ⊤
  exact measureETVDist_comm _ _

variable {U G : Type}

theorem exposed_at (setup : ProbComp U) (read : U → ProbComp G) (u : U) (p : G → Prop) :
    Pr{let z ← (setup >>= fun a => Prod.mk a <$> read a)}[z.1 = u ∧ p z.2] =
      Pr{let a ← setup}[a = u] * Pr{let x ← read u}[p x] := by
  rw [prEvent_bind_eq_tsum,tsum_eq_single u]
  · rw [prEvent_map]
    simp
  · intro a ha
    rw [prEvent_map]
    simp [ha]

theorem same_law_at_of_joint_same_law (setup : ProbComp U) (f g : U → ProbComp G)
    (h : (setup >>= fun a => Prod.mk a <$> f a) =ᵈ (setup >>= fun a => Prod.mk a <$> g a)) (u : U) (hu : u ∈ support setup) :
    f u =ᵈ g u := by
  intro p
  have law := h.prEvent_eq (fun z => z.1 = u ∧ p z.2)
  rw [exposed_at, exposed_at] at law
  have pos : 0 < Pr{let a ← setup}[a = u] := (prEvent_pos_iff _ _).mpr ⟨u,hu,rfl⟩
  exact (ENNReal.mul_right_inj pos.ne' (prEvent_ne_top _)).mp law

end CredProofs.Lemmas.Probability.Distance
