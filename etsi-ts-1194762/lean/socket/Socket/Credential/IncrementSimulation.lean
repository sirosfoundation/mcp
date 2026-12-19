-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IncrementFamily
import Socket.Credential.IncrementSetup

/-! # Adding a public simulation after an arbitrary joint old simulator

There is one setup law independent of the public input. The continuation
is defined for every old output and sees no real openings or witnesses. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Exchange.Shared
attribute [local instance] Description.msgEq

structure Public (d : Description) where
  setup : ProbComp (Params d)
  respond : Params d → Stmt d → d.PK → ProbComp (Output d)

variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
variable (z : Issue.Stmt (install d e)) (pk : d.PK)

def Public.run (s : Public d) (x : Stmt d) (k : d.PK) : ProbComp (Visible.Full d) :=
  packet s.setup (fun a => s.respond a x k)

def Public.Accurate (s : Public d) (ε : ℝ≥0∞) : Prop :=
  ∀ x k w, d.task.relation () (x,k) w →
    distance (d.protocol.honest () (x,k) w) (s.run d x k) ≤ ε

def standard : Public d where
  setup := d.protocol.simulated
  respond a x k := d.protocol.simulate a () (x,k)

theorem standard_accurate (ε : ℝ≥0∞) (old : d.protocol.Private ε) :
    (standard d).Accurate d ε :=
  fun x k w ok => old () (x,k) w ok

def next (s : e.S) (p : Params d) (o : Output d) : ProbComp e.Y :=
  e.alg.simulate s p.1 (predicateInput z (0 : Fin (d.P+1)) o.1)

def add (x : Visible.Full d) : ProbComp (Visible.Full D) :=
  insert d e x <$> Exchange.Shared.fake D z x.1.1 x.2.1 (0 : Fin (d.P+1))

def extend (s : Public d) : Public D where
  setup := do
    let a ← s.setup
    let b ← e.alg.simulated
    pure (a.1,push (S := d.S) a.2 b)
  respond p x k := do
    let a : Params d := (p.1,drop (S := d.S) (A := e.S) p.2)
    let o ← s.respond a (prior d e x) k
    let y ← next d e x (p.2 (0 : Fin (d.P+1)).succ) a o
    pure (o.1,push (S := d.Y) o.2 y)

theorem simulated (s : Public d) :
    (extend d e s).run D z pk =ᵈ (s.run d (prior d e z) pk >>= add d e z) := by
  let old := fun a => s.respond a (prior d e z) pk
  let merge := fun (a : Params d) (o : Output d) (b : e.S) (y : e.Y) =>
    insert d e (a,o) (b,y)
  refine EvalDistEq.trans ?_ ((Independent.Increment.setup_first s.setup e.alg.simulated
    old (next d e z) merge).trans ?_)
  · simp only [Public.run,extend,packet,Independent.Increment.early,bind_assoc,pure_bind,
      map_eq_bind_pure_comp,Function.comp_def,old,merge,insert]
    refine EvalDistEq.bind_right _ fun a => ?_
    refine EvalDistEq.bind_right _ fun b => ?_
    erw [drop_push (S := d.S) a.2 b,read_push (S := d.S) a.2 b]
  · refine EvalDistEq.bind_right _ fun x => ?_
    simp only [Independent.Increment.later,merge,add,Exchange.Shared.fake,SystemProof.fake,
      packet]
    erw [map_bind]
    refine EvalDistEq.bind_right e.alg.simulated fun s => ?_
    erw [Functor.map_map]
    rfl

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
