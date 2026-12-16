-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SessionOracle
import Socket.Credential.IndependentProduct

/-! # Query-only adaptive observers

A request client can keep the replies of its own calls in S. It cannot
read a snapshot by inspecting an argument. Between requests it receives
only the projected reply. A final bounded client may make further calls
on the same oracle, including calls to addresses used by the verifier.
-/

namespace Socket.Credential.Session.Queries
open OracleComp OracleSpec OracleObservation ENNReal

variable {S H R Q Y Z T : Type}

/-- Z contains only the permitted part of a presentation. -/
structure Turn (S H R Q Z : Type) where
  ask : S → Program H R (Q × S)
  queries : ℕ
  bound : ∀ s, IsQueryBoundP (ask s) (· matches .inr _) queries
  observe : S → Q → Z → S

abbrev Transcript (S Q Z : Type) := List (Q × S × Z) × S

structure Test (S H R Q Z T : Type) where
  final : Transcript S Q Z → Program H R T
  queries : ℕ
  bound : ∀ tr, IsQueryBoundP (final tr) (· matches .inr _) queries

def turn (view : Y → Z) (t : Turn S H R Q Z) : Round S H R Q Y where
  ask s _ := t.ask s
  queries := t.queries
  bound s _ := t.bound s
  observe s q y := t.observe s q (view y.1)

def project (view : Y → Z) (k : Kernel Q (Cache H R) Y) : Kernel Q (Cache H R) Z :=
  fun q σ => (fun r => (view r.1,r.2)) <$> k q σ

def hide (view : Y → Z) (x : History S (Cache H R) Q Y) :
    Transcript S Q Z × Cache H R :=
  ((x.1.map (fun r => (r.1.1,r.1.2.1,view r.2.1)),x.2.1),x.2.2)

variable [DecidableEq H] [SampleableType R]

/-- The oracle handler threads the cache while the programs have only
ordinary calls. A refusal is a visible reply and the session continues. -/
noncomputable def run (k : Kernel Q (Cache H R) Z) :
    List (Turn S H R Q Z) → S → Cache H R → ProbComp (Transcript S Q Z × Cache H R)
  | [], s, σ => pure (([],s),σ)
  | t :: ts, s, σ => do
    let a ← (simulateQ roImpl (t.ask s)).run σ
    let o ← k a.1.1 a.2
    let x ← run k ts (t.observe a.1.2 a.1.1 o.1) o.2
    pure (((a.1.1,a.1.2,o.1) :: x.1.1,x.1.2),x.2)

noncomputable def conclude (test : Test S H R Q Z T) (x : Transcript S Q Z × Cache H R) :
    ProbComp (Transcript S Q Z × T) :=
  (fun t => (x.1,t.1)) <$> (simulateQ roImpl (test.final x.1)).run x.2

noncomputable def play (k : Kernel Q (Cache H R) Z) (ts : List (Turn S H R Q Z))
    (s : S) (σ : Cache H R) (test : Test S H R Q Z T) :=
  run k ts s σ >>= conclude test

variable (view : Y → Z) (ts : List (Turn S H R Q Z)) (s : S) (σ : Cache H R)

theorem run_law (k : Kernel Q (Cache H R) Y) :
    run (project view k) ts s σ =
      hide view <$> Session.run k ((ts.map (turn view)).map Round.step) s σ := by
  induction ts generalizing s σ with
  | nil => simp only [run,List.map_nil,Session.run,map_pure]; rfl
  | cons t ts ih =>
    rw [run,List.map_cons,List.map_cons,Session.run,map_bind]
    simp only [Round.step,turn,bind_map_left,project,map_bind,map_pure]
    refine bind_congr fun a => bind_congr fun o => ?_
    rw [ih,bind_map_left]
    rfl

/-- A common bounded final test costs no additional distance, even
if the test reads a cell populated during a rejected presentation. -/
theorem play_bound (k l : Kernel Q (Cache H R) Y) (test : Test S H R Q Z T) :
    tv (play (project view k) ts s σ test) (play (project view l) ts s σ test) ≤
      tv (Session.run k ((ts.map (turn view)).map Round.step) s σ)
        (Session.run l ((ts.map (turn view)).map Round.step) s σ) := by
  unfold play
  apply (postprocess _ _ (conclude test)).trans
  rw [run_law,run_law]
  exact Independent.distance_map (hide view) _ _

end Socket.Credential.Session.Queries
