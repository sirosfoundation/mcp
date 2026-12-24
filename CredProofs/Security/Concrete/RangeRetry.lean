import CredProofs.Security.Concrete.RangeTicket

/-! App. E.C. At most t independent public proposals. A timeout is a separate outcome, including on an honest refusal. The exact conditional timeout rate is the t-th power of the miss probability. -/
namespace CredProofs.Security.Concrete.RangeRetry
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.RangeTicket Schemes.Honest
open Lemmas.Probability.Rate Lemmas.Probability.Events
noncomputable section
variable {X : Type} (b : Finset Word)

def retry (trial : Law (Option X)) : Nat → Law (Option X)
  | 0 => pure none
  | i+1 => do
    match ← trial with
    | none => retry trial i
    | some x => pure (some x)

def expire : Nat → Law Bool
  | 0 => pure true
  | i+1 => do
    let j ← draw (Ticket b)
    if j = blank b then pure false else expire i

def payment (i : Nat) : Cost := (1 - (((b.card : Cost)+1)^3)⁻¹)^i

theorem rate (i : Nat) : probability (expire b i) (· = true) = payment b i := by
  induction i with
  | zero => simp [expire,payment,probability]
  | succ i ih =>
    rw [expire]
    refine (contingent _ _ _ (fun j => j ≠ blank b) (payment b i) ?_).trans ?_
    · intro j _
      by_cases h : j = blank b
      · simp [h,probability,fee]
      · simp only [ite_eq_right h,fee_true h,one_mul,ih]
    rw [Security.Honest.Guards.rate _ (atoms (Ticket b)),payment,payment,pow_succ' _ i]
    simp [Ticket]

theorem law (trial : Law (Option X)) (real : Law X)
    (one : trial =ᵈ (real >>= fun x => flag b x <$> draw (Ticket b))) (i : Nat) :
    retry trial i =ᵈ (do
      let stop ← expire b i
      if stop then pure none else some <$> real) := by
  induction i with
  | zero => simp [retry,expire]
  | succ i ih =>
    rw [retry,expire,bind_assoc]
    refine (one.bind_left _).trans ?_
    simp only [bind_assoc,bind_map_left]
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply EvalDistEq.bind_right
    intro j
    by_cases h : j = blank b
    · simp only [flag,ite_eq_left h,pure_bind,Bool.false_eq_true,ite_false,map_eq_bind_pure_comp]
      exact EvalDistEq.rfl
    · simp only [flag,ite_eq_right h]
      exact (EvalDistEq.bind_const real _).trans ih

open Lemmas.Probability.Distance MeasureTheory

theorem erase (p : Law X) (i : Nat) :
    distance (some <$> p) (do
      let stop ← expire b i
      if stop then pure none else some <$> p) = payment b i := by
  let f := fun stop : Bool => if stop then (pure none : Law (Option X)) else some <$> p
  have up : distance (some <$> p) (expire b i >>= f) ≤ payment b i := by
    rw [← distance_congr (EvalDistEq.bind_const (expire b i) (some <$> p)) (show (expire b i >>= f) =ᵈ (expire b i >>= f) from EvalDistEq.rfl)]
    rw [← rate,← charge]
    apply Lemmas.Probability.Expectation.integrate
    intro u _
    cases u
    · simp [f,distance_self]
    · have h : (true = true) := rfl
      rw [fee_true h]
      let : MeasurableSpace (Option X) := ⊤
      exact measureETVDist_le_one _ _
  refine le_antisymm up ?_
  have miss : probability (expire b i >>= f) (· = none) = payment b i := by
    refine (decide_at _ _ _ (· = true) ?_).trans (rate b i)
    intro z _ y hy
    cases z <;> simp [f,possible] at hy ⊢
    · obtain ⟨x,_,rfl⟩ := hy
      simp
    · exact hy
  let : MeasurableSpace (Option X) := ⊤
  have bound : probability (expire b i >>= f) (· = none) ≤
      probability (some <$> p) (· = none) + distance (expire b i >>= f) (some <$> p) :=
    prEvent_le_prEvent_add_measureETVDist _ _ _ Measurable.of_discrete
  rw [miss,Lemmas.Probability.Distance.symmetry] at bound
  simpa [probability] using bound
end

end CredProofs.Security.Concrete.RangeRetry
