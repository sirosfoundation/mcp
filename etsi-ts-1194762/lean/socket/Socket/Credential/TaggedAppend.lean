-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedCoverage
import Socket.Credential.PluginProjection

/-! # Adding a one-read role to a prefix on the actual cache

A prefix returns an intermediate value, optional private continuation
data and the current cache. In particular a pending rejection can be a
value, not a pre-read stop. The new role's local transcript must recover
its own cell. Its extra cost is charged only at reached public prefixes
and includes the chance of hitting any old reply. -/
namespace Socket.Credential.Tagged
open OracleComp OracleSpec ENNReal MeasureTheory

variable {T U A B H R O W : Type} [DecidableEq H] [SampleableType R]
    (σ : Cache H R) (p : Role U B H R)

def single (u : U) : ProbComp (Result H R B) :=
  match p.ask u with
  | none => pure (none,σ)
  | some h => do
    let x ← (roStep h).run σ
    pure (some (p.answer u x.1),x.2)

def runOne : ProbComp (Result H R B) := p.tape >>= single σ p

def storeOne (cell : B → Option (H × R)) (b : B) : Result H R B :=
  match cell b with
  | none => (none,σ)
  | some (h,y) => if (σ h).isSome then (none,σ)
                  else (some b,Function.update σ h (some y))

def contact (u : U) : Prop := ∃ h, p.ask u = some h ∧ (σ h).isSome

theorem unused (read : p.Readback) (u : U) (fresh : ¬ contact σ p u) :
    single σ p u =ᵈ (do
      let x ← $ᵗ R
      pure (storeOne σ p.cell (p.answer u x))) := by
  cases h : p.ask u with
  | none =>
    simp only [single,h,storeOne,read u,Option.map_none]
    exact (EvalDistEq.bind_const _ _).symm
  | some i =>
    have miss : σ i = none := by
      by_contra hit
      exact fresh ⟨i,h,Option.isSome_iff_ne_none.mpr hit⟩
    simp only [single,h,storeOne,read u,Option.map_some,miss,roStep_run_fresh _ _ miss,
      map_eq_bind_pure_comp,bind_assoc,Function.comp_apply,pure_bind,Option.isSome_none,
      Bool.false_eq_true,ite_false]
    exact EvalDistEq.rfl

theorem one_cost (read : p.Readback) (sc : ProbComp B) :
    Session.tv (runOne σ p) (storeOne σ p.cell <$> sc) ≤
      Pr{let t ← p.tape}[contact σ p t] + Session.tv p.fresh sc := by
  let : MeasurableSpace U := ⊤
  let : MeasurableSpace (Result H R B) := ⊤
  refine (measureETVDist_triangle _ (storeOne σ p.cell <$> p.fresh) _).trans
    (add_le_add ?_ (Independent.distance_map _ _ _))
  simp only [Role.fresh,map_bind,map_pure]
  refine (measureETVDist_bind_bind_le_of_bad p.tape _ _ Measurable.of_discrete
    Measurable.of_discrete (bad := {u | contact σ p u}) MeasurableSet.of_discrete
    0 (ae_of_all _ fun u hu => exact_local (unused σ p read u hu))).trans ?_
  rw [zero_mul,add_zero,prEvent_eq_evalDist p.tape _ Measurable.of_discrete]

variable (pack : A → B → Option O)

def complete (a : A) (z : Result H R B) : Result H R O :=
  (z.1.bind (pack a),z.2)

abbrev Before (A W H R : Type) := Option (A × W) × Cache H R

def expose (z : Before A W H R) : Result H R A := (z.1.map Prod.fst,z.2)

def extend (port : A → W → Role U B H R) (z : Before A W H R) :
    ProbComp (Result H R O) :=
  match z.1 with
  | none => pure (none,z.2)
  | some (a,w) => complete pack a <$> runOne z.2 (port a w)

def extendSim (cell : A → B → Option (H × R)) (sim : A → ProbComp B)
    (z : Result H R A) : ProbComp (Result H R O) :=
  match z.1 with
  | none => pure (none,z.2)
  | some a => complete pack a <$> (storeOne z.2 (cell a) <$> sim a)

/-- The new cost is measured on the visible prefix. Rejected prefixes
pay zero. An old private witness need not be recovered by the simulator. -/
theorem append (old : ProbComp (Before A W H R)) (model : ProbComp (Result H R A))
    (port : A → W → Role U B H R) (cell : A → B → Option (H × R))
    (sim : A → ProbComp B) (cost : A → Cache H R → ℝ≥0∞)
    (eligible : ∀ a w τ, (some (a,w),τ) ∈ support old → (some a,τ) ∈ support model →
      let q := port a w
      q.Readback ∧ q.cell = cell a ∧
        Pr{let u ← q.tape}[contact τ q u] + Session.tv q.fresh (sim a) ≤ cost a τ) :
    Session.tv (old >>= extend pack port) (model >>= extendSim pack cell sim) ≤
      Session.tv (expose <$> old) model +
        Session.average model (fun z => z.1.elim 0 (fun a => cost a z.2)) := by
  have cmp := Session.projected_bind old model expose id
    (extend pack port) (extendSim pack cell sim)
    (fun z => z.1.elim 0 (fun a => cost a z.2))
  rw [id_map] at cmp
  apply cmp
  rintro ⟨_ | ⟨a,w⟩,τ⟩ ho z hz eq
  · rw [← id_eq z,← eq]
    exact (Session.same _).le
  · rw [← id_eq z,← eq] at hz ⊢
    obtain ⟨read,align,fee⟩ := eligible a w τ ho hz
    change Session.tv (complete pack a <$> runOne τ (port a w))
      (complete pack a <$> (storeOne τ (cell a) <$> sim a)) ≤ cost a τ
    rw [← align]
    exact (Independent.distance_map _ _ _).trans ((one_cost _ _ read _).trans fee)

/-- With an always-querying plugin, this is the exact two-role program.
A failed core response is retained as intermediate data until packing. -/
theorem play_append (c : Role T A H R) (asks : ∀ u, ∃ h, p.ask u = some h) :
    play σ pack c p =ᵈ (runOne σ c >>= fun z =>
      extend pack (fun _ (_ : Unit) => p) (z.1.map (fun a => (a,())),z.2)) := by
  simp only [play,runOne,bind_assoc]
  refine EvalDistEq.bind_right _ fun t => ?_
  cases h : c.ask t with
  | none =>
    simp only [attempt,single,h,pure_bind,Option.map_none,extend]
    exact EvalDistEq.bind_const _ _
  | some i =>
    simp only [single,h,bind_assoc,pure_bind,Option.map_some,extend,runOne,map_bind]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _)
    refine EvalDistEq.bind_right _ fun u => ?_
    obtain ⟨j,hj⟩ := asks u
    simp only [attempt,h,hj,map_bind,map_pure,complete,Option.bind_some]
    exact EvalDistEq.rfl

end Socket.Credential.Tagged
