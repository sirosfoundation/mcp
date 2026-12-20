-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Proofs.Priv.OracleReadback

/-! # Three roles on the same table

An execution test, with no authentication or binding assumption. All
three responses use the same masked coordinate. The second plugin
reads a branch bit, selects a cell, reads it twice and may reject.
The verifier either replays the footprint or submits an additional
query. A public simulator computes the entire observation. -/
namespace Socket.Credential.FiniteProbe
open OracleComp OracleSpec OracleObservation
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive Key where
  | core | prior | branch | child (i : Bool) | audit
  deriving DecidableEq

abbrev Table := Cache Key Bool
abbrev Query := Program Key Bool
abbrev Packet := Bool × Bool × Bool × Bool

def ask (i : Key) : Query Bool := (unifSpec + (Key →ₒ Bool)).query (.inr i)
def start (p : Bool) : Table := fun h => if h = .prior then some p else none

def masked (m r : Bool) : Bool := if m then !r else r
def response (v x : Bool) := Bool.xor v x

def pack (v c p b y : Bool) : Packet :=
  (v, response v c, response v p, response v (Bool.xor b y))

def prove (m r : Bool) : Query (Option Packet) := do
  let c ← ask .core
  let p ← ask .prior
  let b ← ask .branch
  let y ← ask (.child b)
  let z ← ask (.child b)
  if z then pure (some (pack (masked m r) c p b y)) else pure none

def check (o : Packet) (extra : Bool) : Query Bool := do
  let c ← ask .core
  let p ← ask .prior
  let b ← ask .branch
  let y ← ask (.child b)
  let z ← ask (.child b)
  if o = pack o.1 c p b y ∧ z then
    if extra then ask .audit else pure true
  else pure false

def written (p c b y : Bool) : Table :=
  Function.update (Function.update (Function.update (start p) .core (some c))
    .branch (some b)) (.child b) (some y)

def result (v p c b y : Bool) : Option Packet × Table :=
  (if y then some (pack v c p b y) else none, written p c b y)

def stage (v p : Bool) : ProbComp (Option Packet × Table) := do
  let c ← $ᵗ Bool
  let b ← $ᵗ Bool
  let y ← $ᵗ Bool
  pure (result v p c b y)

theorem run (m r p : Bool) :
    (simulateQ roImpl (prove m r)).run (start p) = stage (masked m r) p := by
  simp only [prove,ask,simulateQ_bind,StateT.run_bind,simulateQ_spec_query,roImpl,stage]
  rw [roStep_run_fresh _ _ (by rfl),bind_map_left]
  refine bind_congr fun c => ?_
  rw [Derived.roStep_run_cached _ _ (v := p) (by rfl),pure_bind]
  rw [roStep_run_fresh _ _ (by rfl),bind_map_left]
  refine bind_congr fun b => ?_
  rw [roStep_run_fresh _ _ (by rfl),bind_map_left]
  refine bind_congr fun y => ?_
  rw [Derived.roStep_run_cached _ _ (v := y) (Function.update_self ..),pure_bind]
  cases y <;> simp only [Bool.false_eq_true,ite_true,ite_false,simulateQ_pure,StateT.run_pure]
  all_goals rfl

theorem verify (v p c b y : Bool) (extra : Bool) :
    (simulateQ roImpl (check (pack v c p b y) extra)).run (written p c b y) =
      if y then (if extra then (roStep Key.audit).run (written p c b y)
        else pure (true,written p c b y)) else pure (false,written p c b y) := by
  simp only [check,ask,simulateQ_bind,StateT.run_bind,simulateQ_spec_query,roImpl]
  rw [Derived.roStep_run_cached _ _ (v := c) (by rfl),pure_bind,
    Derived.roStep_run_cached _ _ (v := p) (by rfl),pure_bind,
    Derived.roStep_run_cached _ _ (v := b) (by rfl),pure_bind,
    Derived.roStep_run_cached _ _ (v := y) (by exact Function.update_self _ _ _),pure_bind,
    Derived.roStep_run_cached _ _ (v := y) (by exact Function.update_self _ _ _),pure_bind]
  cases y <;> cases extra <;> simp [pack,roImpl]


abbrev Report := (Option Packet × Table) × Option Bool × Table

def finish (extra : Bool) (x : Option Packet × Table) : ProbComp Report :=
  match x.1 with
  | none => pure (x,none,x.2)
  | some o => (fun z => (x,some z.1,z.2)) <$> (simulateQ roImpl (check o extra)).run x.2

def observe (m p extra : Bool) : ProbComp Report := do
  let r ← $ᵗ Bool
  let x ← (simulateQ roImpl (prove m r)).run (start p)
  finish extra x

def publicView (p extra : Bool) : ProbComp Report := do
  let v ← $ᵗ Bool
  let x ← stage v p
  finish extra x

theorem simulation (m p extra : Bool) : observe m p extra =ᵈ publicView p extra := by
  have h : Function.Bijective (masked m) := by
    cases m
    · exact Function.bijective_id
    · exact Equiv.boolNot.bijective
  have E := (SampleableType.map_uniformSample_evalDistEq_of_bijective h).bind_left
    (fun v => stage v p >>= finish extra)
  rw [bind_map_left] at E
  simp only [observe,run,publicView]
  exact E

theorem late (v p c b extra : Bool) :
    finish extra (result v p c b false) =
      pure ((none, written p c b false),none,written p c b false) ∧
    written p c b false (.child b) = some false ∧ written p c b false .prior = some p :=
  ⟨rfl, Function.update_self .., rfl⟩

theorem released (v p c b : Bool) :
    finish false (result v p c b true) =
      pure (result v p c b true,some true,written p c b true) := by
  simp only [finish,result,ite_true,verify,ite_false,Bool.false_eq_true,map_pure]

theorem additional (v p c b : Bool) :
    finish true (result v p c b true) =
      (fun a => (result v p c b true,some a,
        Function.update (written p c b true) Key.audit (some a))) <$> ($ᵗ Bool) := by
  simp only [finish,result,ite_true,verify]
  rw [roStep_run_fresh _ _ (by rfl),Functor.map_map]

end Socket.Credential.FiniteProbe
