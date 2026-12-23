import CredProofs.Lemmas.Probability.Distance

/-! §V. Expectation over the actual execution. Parameters, replies and refusal histories may have arbitrary discrete types. -/
namespace CredProofs.Lemmas.Probability.Expectation
open OracleComp OracleSpec ENNReal MeasureTheory

open Distance

variable {A B : Type}

theorem integral (p : Law A) (f : A → Cost) :
    mean p f = letI : MeasurableSpace A := ⊤
               ∫⁻ a, f a ∂𝒟[p] := by
  let : MeasurableSpace A := ⊤
  exact (lintegral_evalDist_eq_tsum p f).symm

theorem under_bind (p : Law A) (q : A → Law B) (w : B → Cost) :
    mean (p >>= q) w = mean p (fun a => mean (q a) w) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  simp only [integral]
  exact lintegral_evalDist_bind p q Measurable.of_discrete Measurable.of_discrete

theorem on_pure (a : A) (f : A → Cost) : mean (pure a) f = f a := by
  let : MeasurableSpace A := ⊤
  simp [integral]

theorem under_map (p : Law A) (g : A → B) (w : B → Cost) :
    mean (g <$> p) w = mean p (fun a => w (g a)) := by
  simp only [map_eq_bind_pure_comp,Function.comp_def,under_bind,on_pure]

theorem constant (p : Law A) (a : Cost) : mean p (fun _ => a) = a := by
  let : MeasurableSpace A := ⊤
  simp [integral]

theorem add (p : Law A) (f g : A → Cost) :
    mean p (fun a => f a + g a) = mean p f + mean p g := by
  simp only [mean,mul_add,tsum_add]

theorem plus (p : Law A) (a : Cost) (f : A → Cost) :
    mean p (fun x => a + f x) = a + mean p f := by
  rw [add,constant]

theorem monotone (p : Law A) (f g : A → Cost) (h : ∀ a, possible p a → f a ≤ g a) :
    mean p f ≤ mean p g := by
  let : MeasurableSpace A := ⊤
  simp only [integral]
  exact lintegral_mono_ae (ae_evalDist_of_forall_mem_support p h)

theorem bound (p : Law A) (f : A → Cost) (b : Cost)
    (h : ∀ a, possible p a → f a ≤ b) : mean p f ≤ b :=
  (monotone p f (fun _ => b) h).trans_eq (constant p b)

theorem bind_probability (p : Law A) (f : A → Law B) (e : B → Prop) :
    probability (p >>= f) e = mean p (fun x => probability (f x) e) := by
  unfold mean probability
  rw [prEvent_bind_eq_tsum]

theorem integrate (p : Law A) (f g : A → Law B) (cost : A → Cost)
    (h : ∀ a, possible p a → distance (f a) (g a) ≤ cost a) :
    distance (p >>= f) (p >>= g) ≤ mean p cost := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  rw [integral]
  exact measureETVDist_bind_bind_le_lintegral p f g Measurable.of_discrete Measurable.of_discrete
    cost (ae_evalDist_of_forall_mem_support p h)

theorem weighted (p q : Law A) (f g : A → Law B) (cost : A → Cost)
    (h : ∀ a, possible p a → distance (f a) (g a) ≤ cost a) :
    distance (p >>= f) (q >>= g) ≤ distance p q + mean p cost := by
  rw [add_comm]
  exact (triangle _ (p >>= g) _).trans
    (add_le_add (integrate p f g cost h) (distance_bind_le_of_common_kernel p q g))

end CredProofs.Lemmas.Probability.Expectation
