-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.Attempt

/-! # Adaptive public calls with a shared state

The observer sees both public states in each round and can use
randomness before choosing a request. One comparison call may involve
two wallets directly. A loss can depend on the adaptive request and
the state at the time of the request. Only paths supported by the
second execution are charged. -/

namespace Socket.Credential.Session

open OracleComp OracleSpec ENNReal MeasureTheory

variable {S H R Y A B : Type}

abbrev Kernel (R H Y : Type) := R → H → ProbComp (Y × H)

structure Step (S H R Y : Type) where
  ask : S → H → ProbComp (R × S × H)
  observe : S → R → (Y × H) → S

abbrev History (S H R Y : Type) :=
  List ((R × S × H) × (Y × H)) × S × H

def run (call : Kernel R H Y) : List (Step S H R Y) → S → H → ProbComp (History S H R Y)
  | [], s, h => pure ([],s,h)
  | step :: rest, s, h => do
    let q ← step.ask s h
    let out ← call q.1 q.2.2
    let tail ← run call rest (step.observe q.2.1 q.1 out) out.2
    pure ((q,out) :: tail.1,tail.2)

noncomputable def tv (a b : ProbComp A) : ℝ≥0∞ :=
  let : MeasurableSpace A := ⊤
  measureETVDist a b

noncomputable def average (draw : ProbComp A) (cost : A → ℝ≥0∞) : ℝ≥0∞ :=
  let : MeasurableSpace A := ⊤
  ∫⁻ a, cost a ∂𝒟[draw]

theorem same (p : ProbComp A) : tv p p = 0 := by
  let : MeasurableSpace A := ⊤
  exact measureETVDist_self p

theorem postprocess (p q : ProbComp A) (observe : A → ProbComp B) :
    tv (p >>= observe) (q >>= observe) ≤ tv p q := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  exact measureETVDist_bind_le p q observe Measurable.of_discrete

theorem weighted (p q : ProbComp A) (f g : A → ProbComp B) (cost : A → ℝ≥0∞)
    (h : ∀ a ∈ support q, tv (f a) (g a) ≤ cost a) :
    tv (p >>= f) (q >>= g) ≤ tv p q + average q cost := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  refine (measureETVDist_triangle _ (q >>= f) _).trans (add_le_add (postprocess p q f) ?_)
  exact measureETVDist_bind_bind_le_lintegral q f g Measurable.of_discrete Measurable.of_discrete
    cost (ae_evalDist_of_forall_mem_support q h)

theorem average_le (draw : ProbComp A) (f : A → ℝ≥0∞) {b : ℝ≥0∞}
    (h : ∀ a ∈ support draw, f a ≤ b) : average draw f ≤ b := by
  let : MeasurableSpace A := ⊤
  have ha : f ≤ᵐ[𝒟[draw]] (fun _ => b) := ae_evalDist_of_forall_mem_support draw h
  exact (lintegral_mono_ae ha).trans (by simp)

theorem average_mono (draw : ProbComp A) (f g : A → ℝ≥0∞)
    (h : ∀ a ∈ support draw, f a ≤ g a) : average draw f ≤ average draw g := by
  let : MeasurableSpace A := ⊤
  exact lintegral_mono_ae (ae_evalDist_of_forall_mem_support draw h)

variable (left right : Kernel R H Y)

/-- The expected sum of the actual one-call distances, along just the
right-hand process. A round with no possible disagreement costs zero. -/
noncomputable def charge : List (Step S H R Y) → S → H → ℝ≥0∞
  | [], _, _ => 0
  | step :: rest, s, h => average (step.ask s h) fun q =>
      tv (left q.1 q.2.2) (right q.1 q.2.2) +
      average (right q.1 q.2.2) fun out =>
        charge rest (step.observe q.2.1 q.1 out) out.2

theorem adaptive (steps : List (Step S H R Y)) (s : S) (h : H) :
    tv (run left steps s h) (run right steps s h) ≤ charge left right steps s h := by
  induction steps generalizing s h with
  | nil => simp only [run,same,charge,le_refl]
  | cons step rest ih =>
    rw [run,run,charge]
    refine (weighted (step.ask s h) (step.ask s h) _ _ (fun q =>
      tv (left q.1 q.2.2) (right q.1 q.2.2) +
      average (right q.1 q.2.2) (fun out => charge left right rest
        (step.observe q.2.1 q.1 out) out.2)) ?_).trans_eq ?_
    · intro q _
      refine (weighted (left q.1 q.2.2) (right q.1 q.2.2) _ _
        (fun out => charge left right rest (step.observe q.2.1 q.1 out) out.2) ?_).trans le_rfl
      intro out _
      exact (postprocess _ _ (fun tail : History S H R Y =>
        pure ((q,out) :: tail.1,tail.2))).trans (ih _ _)
    · rw [same,zero_add]

/-- At each request the charge is supplied by a local public
certificate. Different histories may spend a different amount of
the remaining budget. No restriction is needed on unreachable inputs. -/
def Budget (permit : R → H → ℝ≥0∞ → Prop) :
    List (Step S H R Y) → S → H → ℝ≥0∞ → Prop
  | [], _, _, _ => True
  | step :: rest, s, h, total =>
      ∀ q ∈ support (step.ask s h), ∃ here later, permit q.1 q.2.2 here ∧ here + later ≤ total ∧
        ∀ out ∈ support (right q.1 q.2.2),
          Budget permit rest (step.observe q.2.1 q.1 out) out.2 later

theorem charge_le (permit : R → H → ℝ≥0∞ → Prop)
    (localBound : ∀ r h ε, permit r h ε → tv (left r h) (right r h) ≤ ε)
    (steps : List (Step S H R Y)) (s : S) (h : H) (total : ℝ≥0∞)
    (path : Budget right permit steps s h total) : charge left right steps s h ≤ total := by
  induction steps generalizing s h total with
  | nil => exact zero_le
  | cons step rest ih =>
    rw [charge]
    refine average_le _ _ (fun q hq => ?_)
    obtain ⟨here,later,ok,bound,tail⟩ := path q hq
    exact (add_le_add (localBound _ _ _ ok)
      (average_le _ _ (fun out ho => ih _ _ later (tail out ho)))).trans bound

theorem bounded (permit : R → H → ℝ≥0∞ → Prop)
    (localBound : ∀ r h ε, permit r h ε → tv (left r h) (right r h) ≤ ε)
    (steps : List (Step S H R Y)) (s : S) (h : H) (total : ℝ≥0∞)
    (path : Budget right permit steps s h total) :
    tv (run left steps s h) (run right steps s h) ≤ total :=
  (adaptive left right steps s h).trans (charge_le left right permit localBound steps s h total path)


theorem eq_of_zero {p q : ProbComp A} (h : tv p q ≤ 0) : p =ᵈ q := by
  let : MeasurableSpace A := ⊤
  exact EvalDistEq.of_evalDist_eq ((measureETVDist_eq_zero_iff p q).mp (le_antisymm h zero_le))

/-- The expected local allowance, conditional on the actual observed
prefix. It suffices to bound the local distance on the supported paths. -/
noncomputable def expected (allow : R → H → ℝ≥0∞) :
    List (Step S H R Y) → S → H → ℝ≥0∞
  | [], _, _ => 0
  | step :: rest, s, h => average (step.ask s h) fun q =>
      allow q.1 q.2.2 + average (right q.1 q.2.2) fun out =>
        expected allow rest (step.observe q.2.1 q.1 out) out.2

def OnPath (ok : R → H → Prop) : List (Step S H R Y) → S → H → Prop
  | [], _, _ => True
  | step :: rest, s, h =>
      ∀ q ∈ support (step.ask s h), ok q.1 q.2.2 ∧
        ∀ out ∈ support (right q.1 q.2.2), OnPath ok rest (step.observe q.2.1 q.1 out) out.2

theorem charge_expected (allow : R → H → ℝ≥0∞) (ok : R → H → Prop)
    (bound : ∀ r h, ok r h → tv (left r h) (right r h) ≤ allow r h)
    (steps : List (Step S H R Y)) (s : S) (h : H) (path : OnPath right ok steps s h) :
    charge left right steps s h ≤ expected right allow steps s h := by
  induction steps generalizing s h with
  | nil => exact le_rfl
  | cons step rest ih =>
    rw [charge,expected]
    apply average_mono
    intro q hq
    obtain ⟨good,future⟩ := path q hq
    exact add_le_add (bound _ _ good) (average_mono _ _ _ (fun z hz => ih _ _ (future z hz)))

/-- Every delivered observation under a common prefix survives
arbitrary randomized postprocessing with this same allowance. -/
theorem observed (allow : R → H → ℝ≥0∞) (ok : R → H → Prop)
    (bound : ∀ r h, ok r h → tv (left r h) (right r h) ≤ allow r h)
    (steps : List (Step S H R Y)) (s : S) (h : H) (path : OnPath right ok steps s h)
    (observe : History S H R Y → ProbComp A) :
    tv (run left steps s h >>= observe) (run right steps s h >>= observe) ≤
      expected right allow steps s h :=
  (postprocess _ _ observe).trans ((adaptive left right steps s h).trans
    (charge_expected left right allow ok bound steps s h path))

def Follows (rel : H → H → Prop) :
    H → List ((R × S × H) × (Y × H)) → H → Prop
  | h, [], h' => h' = h
  | h, (q,out) :: rest, h' => rel h q.2.2 ∧ rel q.2.2 out.2 ∧ Follows rel out.2 rest h'

theorem follows (rel : H → H → Prop)
    (calls : ∀ r h, ∀ z ∈ support (right r h), rel h z.2)
    (steps : List (Step S H R Y)) (s : S) (h : H)
    (observer : ∀ step ∈ steps, ∀ x t, ∀ q ∈ support (step.ask x t), rel t q.2.2)
    {z : History S H R Y} (hz : z ∈ support (run right steps s h)) : Follows rel h z.1 z.2.2 := by
  induction steps generalizing s h z with
  | nil =>
    rw [run,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact rfl
  | cons step rest ih =>
    rw [run] at hz
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
    obtain ⟨q,hq,out,ho,v,hv,rfl⟩ := hz
    exact ⟨observer step (by simp) _ _ _ hq,calls _ _ _ ho,
      ih _ _ (fun t ht => observer t (List.mem_cons_of_mem _ ht)) hv⟩

end Socket.Credential.Session
