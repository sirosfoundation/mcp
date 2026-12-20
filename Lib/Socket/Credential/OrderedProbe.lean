-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedWallet
import Socket.Credential.FiniteProbe

/-! # Three actual ordered roles on one Boolean table

This regression runs the generic wallet and verifier. The probe's packet
is displayed as a front and three tagged replies. Every return, decision
and cache is retained, including the final role's late rejection. -/

namespace Socket.Credential.OrderedProbe
open OracleComp OracleSpec FiniteProbe
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive Role where
  | core | prior | last

abbrev Reply (_ : Role) := Bool
abbrev History := Ordered.Packet Bool Reply
abbrev Visible := Ordered.Shown Bool Reply Key Bool
abbrev State := Ordered.Private Unit Bool Reply Key Bool
abbrev Output := Ordered.Report Bool Reply Key Bool

def schedule : List Role := [.core,.prior,.last]

def seed (v p : Bool) : State := (some ((v,[]),()),start p)

def prover : Ordered.Prover Unit Bool Reply Key Bool
  | .core,_,x => do
    let c ← ask .core
    pure (some (response x.1 c))
  | .prior,_,x => do
    let p ← ask .prior
    pure (some (response x.1 p))
  | .last,_,x => do
    let b ← ask .branch
    let y ← ask (.child b)
    let z ← ask (.child b)
    if z then pure (some (response x.1 (Bool.xor b y))) else pure none

def expand (o : Packet) : History :=
  (o.1,[⟨.core,o.2.1⟩,⟨.prior,o.2.2.1⟩,⟨.last,o.2.2.2⟩])

def showTable (z : Option Packet × Table) : Visible := (z.1.map expand,z.2)

def showReport (z : Report) : Output := (showTable z.1,z.2)

theorem process (v p : Bool) :
    Ordered.expose <$> Ordered.process prover (pure (seed v p)) schedule =
      showTable <$> stage v p := by
  simp only [Ordered.process,schedule,List.foldl_cons,List.foldl_nil,seed,pure_bind,
    Ordered.realStep,prover,Ordered.append,Ordered.push,Option.map_some,List.nil_append,
    List.cons_append,ask,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,roImpl,StateT.run_bind,
    StateT.run_pure,map_bind,map_pure,bind_assoc,stage]
  rw [roStep_run_fresh _ _ (by rfl),bind_map_left]
  refine bind_congr fun c => ?_
  rw [Derived.roStep_run_cached _ _ (v := p) (by rfl),pure_bind]
  rw [roStep_run_fresh _ _ (by rfl),bind_map_left]
  refine bind_congr fun b => ?_
  rw [roStep_run_fresh _ _ (by rfl),bind_map_left]
  refine bind_congr fun y => ?_
  rw [Derived.roStep_run_cached _ _ (v := y) (Function.update_self ..),pure_bind]
  cases y <;> simp only [ite_true,ite_false,Bool.false_eq_true,simulateQ_pure,
    StateT.run_pure,map_pure]
  all_goals rfl

def verify (extra v : Bool) : Sigma Reply → Query Bool
  | ⟨.core,a⟩ => do
    let c ← ask .core
    pure (decide (a = response v c))
  | ⟨.prior,a⟩ => do
    let p ← ask .prior
    pure (decide (a = response v p))
  | ⟨.last,a⟩ => do
    let b ← ask .branch
    let y ← ask (.child b)
    let z ← ask (.child b)
    if a = response v (Bool.xor b y) ∧ z then
      if extra then ask .audit else pure true
    else pure false

def observer (extra : Bool) : Ordered.Observer Bool Reply Key Bool where
  release _ := true
  verify := verify extra

theorem repeated (v p c b extra : Bool) :
    let x := expand (pack v c p b true)
    (simulateQ roImpl (VerifySchedule.verify (verify extra v) x.2)).run (written p c b true) =
      if extra then (roStep Key.audit).run (written p c b true)
      else pure (true,written p c b true) := by
  simp only [expand,pack,VerifySchedule.verify,verify,ask,simulateQ_bind,
    simulateQ_spec_query,simulateQ_pure,roImpl,StateT.run_bind,StateT.run_pure,pure_bind,bind_assoc]
  rw [Derived.roStep_run_cached _ _ (v := c) (by rfl),pure_bind,
    Derived.roStep_run_cached _ _ (v := p) (by rfl),pure_bind,
    Derived.roStep_run_cached _ _ (v := b) (by rfl),pure_bind,
    Derived.roStep_run_cached _ _ (v := true) (by exact Function.update_self _ _ _),pure_bind,
    Derived.roStep_run_cached _ _ (v := true) (by exact Function.update_self _ _ _),pure_bind]
  cases extra <;> simp [roImpl]

theorem final_step (v p c b y extra : Bool) :
    Ordered.finish (observer extra) (showTable (result v p c b y)) =
      showReport <$> finish extra (result v p c b y) := by
  cases y with
  | false => rw [(late v p c b extra).1,map_pure]; rfl
  | true =>
    simp only [result,ite_true,showTable,Option.map_some,finish,Ordered.finish,
      observer,FiniteProbe.verify,Functor.map_map]
    erw [repeated v p c b extra]
    rfl

theorem real (v p extra : Bool) :
    Ordered.real (observer extra) prover (pure (seed v p)) schedule =
      showReport <$> (stage v p >>= finish extra) := by
  rw [Ordered.real,process,bind_map_left]
  simp only [stage,map_bind,bind_assoc,pure_bind,final_step]

def observed (m p extra : Bool) : ProbComp Output := do
  let r ← $ᵗ Bool
  Ordered.real (observer extra) prover (pure (seed (masked m r) p)) schedule

theorem unfiltered (m p extra : Bool) :
    observed m p extra = showReport <$> observe m p extra := by
  simp only [observed,real,observe,run,map_bind]

theorem simulation (m p extra : Bool) :
    observed m p extra =ᵈ showReport <$> publicView p extra := by
  rw [unfiltered]
  exact (FiniteProbe.simulation m p extra).map showReport

end Socket.Credential.OrderedProbe
