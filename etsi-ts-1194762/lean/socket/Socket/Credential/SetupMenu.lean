-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.VisibleSetup

/-! # Adaptive reuse of a single visible setup

Each requested statement invokes a fresh independent local program on
the same public parameters. The observer sees the setup and may adapt
to every prior answer. A fixed list gives a budget of request slots,
including repeats. Its order is immaterial. The experiment may leave
unused slots. The bound sums the costs of these permitted requests,
not merely those selected after seeing the public parameters. -/

namespace Socket.Credential.Session.Visible

open OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {A B I S : Type}

abbrev Round (S I B : Type) := Step S Unit I B

def answer (f : A → I → ProbComp B) (a : A) : Kernel I Unit B :=
  fun i _ => (fun b => (b,())) <$> f a i

/-- All the permitted schedules may use the same public setup. -/
def Allowed (g : A → I → ProbComp B) (a : A) :
    List (Round S I B) → S → List I → Prop
  | [], _, _ => True
  | t :: ts,s,slots =>
    ∀ q ∈ support (t.ask s ()), ∃ left, slots.Perm (q.1 :: left) ∧
      ∀ out ∈ support (answer g a q.1 q.2.2), Allowed g a ts (t.observe q.2.1 q.1 out) left

noncomputable def cost (slots : List I) (loss : I → ℝ≥0∞) := (slots.map loss).sum

theorem cost_mono (slots : List I) {c d : I → ℝ≥0∞}
    (h : ∀ i ∈ slots, c i ≤ d i) : cost slots c ≤ cost slots d := by
  induction slots with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [cost,List.map_cons,List.sum_cons]
    exact add_le_add (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem average_cost (p : ProbComp A) (slots : List I) (v : A → I → ℝ≥0∞) :
    average p (fun a => cost slots (v a)) =
      cost slots (fun i => average p (fun a => v a i)) := by
  let : MeasurableSpace A := ⊤
  induction slots with
  | nil => simp [cost,average]
  | cons i l ih =>
    simp only [cost,average,List.map_cons,List.sum_cons] at *
    rw [lintegral_add_left Measurable.of_discrete,ih]

theorem conditional (f g : A → I → ProbComp B) (a : A)
    (play : List (Round S I B)) (s : S) (slots : List I)
    (ok : Allowed g a play s slots) :
    tv (run (answer f a) play s ()) (run (answer g a) play s ()) ≤
      cost slots (fun i => tv (f a i) (g a i)) := by
  let v := fun i => tv (f a i) (g a i)
  let permit : I → Unit → ℝ≥0∞ → Prop := fun i _ c => c = v i
  refine bounded _ _ permit ?_ _ s _ _ ?_
  · rintro i _ _ rfl
    let : MeasurableSpace B := ⊤
    let : MeasurableSpace (B × Unit) := ⊤
    exact measureETVDist_map_le _ _ _ Measurable.of_discrete
  induction play generalizing s slots with
  | nil => trivial
  | cons t ts ih =>
    intro q hq
    obtain ⟨left,hperm,more⟩ := ok q hq
    refine ⟨v q.1,cost left v,rfl,?_,fun out hout => ih _ left (more out hout)⟩
    exact le_of_eq (by simpa only [cost,List.map_cons,List.sum_cons] using
      (hperm.map v).sum_eq.symm)

variable (p q : ProbComp A) (f g : A → I → ProbComp B)
    (play : A → List (Round S I B)) (start : A → S)

def interact : ProbComp (A × History S Unit I B) :=
   showWith p (fun a => run (answer f a) (play a) (start a) ())

/-- The budget is checked on paths in one experiment only.
Use a uniform policy over requests if the setup laws differ. -/
theorem reuse (slots : List I)
    (ok : ∀ a ∈ support p, Allowed g a (play a) (start a) slots)
    (loss : I → ℝ≥0∞)
    (one : ∀ i ∈ slots, tv (showWith p (fun a => f a i))
      (showWith p (fun a => g a i)) ≤ loss i) :
    tv (interact p f play start) (interact p g play start) ≤ cost slots loss := by
  unfold interact
  rw [showWith_distance]
  refine (average_mono _ _ _ (fun a ha =>
    conditional f g a (play a) (start a) slots (ok a ha))).trans ?_
  rw [average_cost]
  refine cost_mono slots (fun i hi => ?_)
  rw [← showWith_distance]
  exact one _ hi

/-- When setup laws differ we charge their distance once for the
outer setup and again in each one-call comparison. -/
theorem reuseDifferent (slots : List I)
    (ok : ∀ a ∈ support p, Allowed g a (play a) (start a) slots)
    (loss : I → ℝ≥0∞)
    (one : ∀ i ∈ slots, tv (showWith p (fun a => f a i))
      (showWith q (fun a => g a i)) ≤ loss i) :
    tv (interact p f play start) (interact q g play start) ≤
      cost slots (fun i => loss i + tv p q) + tv p q := by
  let : MeasurableSpace (A × History S Unit I B) := ⊤
  refine (measureETVDist_triangle _ (interact p g play start) _).trans (add_le_add ?_ ?_)
  · refine reuse _ _ _ _ _ slots ok _ (fun i hi => ?_)
    rw [showWith_distance]
    exact (average_distance_le _ q _ _).trans (add_le_add (one _ hi) le_rfl)
  · exact postprocess _ _ _

end Socket.Credential.Session.Visible
