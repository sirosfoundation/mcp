-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SetupMenu

/-! # Charging expected uses of each request

An adaptive schedule may use random choices, repeat a request and
terminate with unused capacity. For each visible setup value, count
visits in the right experiment only. We first prove an exact expansion
of the expected hybrid charge. The request space need not be finite. -/

namespace Socket.Credential.Session.Visible

open OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {A I S B : Type}

theorem average_sum (p : ProbComp A) (f : A → I → ℝ≥0∞) :
    average p (fun a => ∑' i, f a i) = ∑' i, average p (fun a => f a i) := by
  let : MeasurableSpace A := ⊤
  simp only [average,lintegral_evalDist_eq_tsum,← ENNReal.tsum_mul_left]
  exact tsum_comm

theorem average_sum_weight (p : ProbComp A) (f : A → I → ℝ≥0∞) (w : I → ℝ≥0∞) :
    average p (fun a => ∑' i, f a i * w i) =
      ∑' i, average p (fun a => f a i) * w i := by
  let : MeasurableSpace A := ⊤
  rw [average_sum]
  refine tsum_congr fun i => ?_
  simp only [average,lintegral_evalDist_eq_tsum,← ENNReal.tsum_mul_right,mul_assoc]

noncomputable def hit (i j : I) : ℝ≥0∞ := by
  classical
  exact if j = i then 1 else 0

theorem unit_sum (w : I → ℝ≥0∞) (j : I) :
    (∑' i, hit i j * w i) = w j := by
  rw [tsum_eq_single j (fun i ne => by simp [hit,Ne.symm ne])]
  simp [hit]

variable (r : Kernel I Unit B)

noncomputable def visits (steps : List (Round S I B)) (s : S) (i : I) : ℝ≥0∞ :=
  expected r (fun j _ => hit i j) steps s ()

theorem expand (steps : List (Round S I B)) (s : S) (w : I → ℝ≥0∞) :
    expected r (fun i _ => w i) steps s () = ∑' i, visits r steps s i * w i := by
  induction steps generalizing s with
  | nil => simp [expected,visits]
  | cons t ts ih =>
    simp only [visits,expected]
    rw [← average_sum_weight]
    refine congrArg (average _) ?_
    funext q
    simp only [add_mul,tsum_add,unit_sum]
    rw [← average_sum_weight]
    refine congrArg (w q.1 + ·) (congrArg (average _) ?_)
    funext out
    exact ih _

variable (f g : A → I → ProbComp B)

theorem one_setup (a : A) (steps : List (Round S I B)) (s : S) :
    tv (run (answer f a) steps s ()) (run (answer g a) steps s ()) ≤
      ∑' i, visits (answer g a) steps s i * tv (f a i) (g a i) := by
  let w := fun i => tv (f a i) (g a i)
  rw [← expand _ steps s w]
  refine (adaptive _ _ _ _ _).trans (charge_expected _ _ _ (fun _ _ => True) ?_ _ _ _ ?_)
  · intro i _ _
    let : MeasurableSpace B := ⊤
    let : MeasurableSpace (B × Unit) := ⊤
    exact measureETVDist_map_le _ _ _ Measurable.of_discrete
  · induction steps generalizing s with
    | nil => trivial
    | cons t ts ih => intro q _; exact ⟨trivial,fun _ _ => ih _⟩

variable (p : ProbComp A) (play : A → List (Round S I B)) (start : A → S)

/-- Keep the dependence between each request's popularity and its
conditional distance. This does not require independence of choices. -/
theorem weighted_visits :
    tv (interact p f play start) (interact p g play start) ≤
      ∑' i, average p (fun a =>
        visits (answer g a) (play a) (start a) i * tv (f a i) (g a i)) := by
  unfold interact
  rw [showWith_distance,← average_sum]
  exact average_mono _ _ _ (fun a _ => one_setup f g a (play a) (start a))

/-- Each weight bounds the conditional expected visit count uniformly
across supported public setups. The observations need not be independent.
Individual histories can use a request more often than its weight. -/
theorem exposure (weights loss : I → ℝ≥0∞)
    (control : ∀ a ∈ support p, ∀ i, visits (answer g a) (play a) (start a) i ≤ weights i)
    (each : ∀ i, tv (showWith p (fun a => f a i))
      (showWith p (fun a => g a i)) ≤ loss i) :
    tv (interact p f play start) (interact p g play start) ≤
      ∑' i, weights i * loss i := by
  let : MeasurableSpace A := ⊤
  refine (weighted_visits f g p play start).trans (tsum_le_tsum (fun i => ?_))
  refine (average_mono _ _ (fun a => weights i * tv (f a i) (g a i))
    (fun a ha => mul_le_mul_left (control a ha i) _)).trans ?_
  have hi := each i
  rw [showWith_distance] at hi
  refine LE.le.trans ?_ (mul_le_mul_right hi (weights i))
  exact (lintegral_const_mul _ Measurable.of_discrete).le

theorem exposure_common (weights : I → ℝ≥0∞) (loss : ℝ≥0∞)
    (control : ∀ a ∈ support p, ∀ i, visits (answer g a) (play a) (start a) i ≤ weights i)
    (each : ∀ i, tv (showWith p (fun a => f a i))
      (showWith p (fun a => g a i)) ≤ loss) :
    tv (interact p f play start) (interact p g play start) ≤
      (∑' i, weights i) * loss := by
  rw [← ENNReal.tsum_mul_right]
  exact exposure f g p play start weights (fun _ => loss) control each

/-- The expected excess over any proposed weights is charged additively.
For example one may take the unconditional expected visit counts as
weights and charge their variation with the public setup. -/
noncomputable def excess (weights : I → ℝ≥0∞) := average p fun a =>
  ∑' i, (visits (answer g a) (play a) (start a) i - weights i)

theorem smooth (weights loss : I → ℝ≥0∞)
    (each : ∀ i, tv (showWith p (fun a => f a i))
      (showWith p (fun a => g a i)) ≤ loss i) :
    tv (interact p f play start) (interact p g play start) ≤
      (∑' i, weights i * loss i) + excess g p play start weights := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  unfold excess
  rw [average_sum,← tsum_add]
  refine (weighted_visits f g p play start).trans (tsum_le_tsum (fun i => ?_))
  let m := fun a => visits (answer g a) (play a) (start a) i
  let t := fun a => tv (f a i) (g a i)
  refine (average_mono _ _ (fun a => weights i * t a + (m a - weights i))
    (fun a _ => ?_)).trans ?_
  · change m a * t a ≤ _
    have ht : t a ≤ 1 := measureETVDist_le_one _ _
    calc
      _ ≤ (weights i + (m a - weights i)) * t a :=
        mul_le_mul_left le_add_tsub _
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_of_le_one_right' ht)
  · have hi := each i
    rw [showWith_distance] at hi
    unfold average
    rw [lintegral_add_left Measurable.of_discrete,lintegral_const_mul _ Measurable.of_discrete]
    exact add_le_add (mul_le_mul_right hi (weights i)) le_rfl

end Socket.Credential.Session.Visible
