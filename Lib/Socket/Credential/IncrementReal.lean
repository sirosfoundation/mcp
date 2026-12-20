-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IncrementFamily

/-! # Exact projection of the honest extended presentation

This distribution samples one honest opening tape, retaining it privately
for the last call. It exposes the complete old view before any checks. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Exchange.Shared
attribute [local instance] Description.msgEq

variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
variable (z : Issue.Stmt (install d e)) (pk : d.PK)
variable (w : Visible.Witness (install d e))

abbrev State := d.U × Exchange.Shared.Tape d × Restore.CorePair d × Restore.Predicates d

def start : ProbComp (State d) := do
  let u ← d.c.setup
  let r ← d.c.tape d.N u
  let cd ← Restore.orig d (prior d e z) pk (before d e w) u r
  let ys ← Restore.rest d (prior d e z) (before d e w) u r
  pure (u,r,cd,ys)

def showOld (t : State d) : Visible.Full d :=
  Restore.joinAll d t.1 (commitments d (prior d e z) w.1 t.1 t.2.1) t.2.2.1 t.2.2.2

def real (t : State d) : ProbComp (Visible.Full D) :=
  let v := showOld d e z w t
  insert d e v <$> Exchange.Shared.honest D z w.1 w.2.2 t.1 v.2.1 t.2.1 (0 : Fin (d.P+1))

theorem start_law :
    showOld d e z w <$> start d e z pk w =ᵈ
      d.protocol.honest () (prior d e z,pk) (before d e w) := by
  refine EvalDistEq.trans ?_ (Restore.full d (prior d e z) pk (before d e w)).symm
  simp only [start,showOld,Restore.both,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  rfl

theorem real_law :
    (D).protocol.honest () (z,pk) w =ᵈ (start d e z pk w >>= real d e z w) := by
  refine (Restore.full D z pk w).trans ?_
  simp only [start,Restore.both,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right d.c.setup fun u => ?_
  refine EvalDistEq.bind_right (d.c.tape d.N u) fun r => ?_
  refine EvalDistEq.bind_right (Restore.orig d (prior d e z) pk (before d e w) u r) fun cd => ?_
  let v := commitments d (prior d e z) w.1 u r
  let f := Exchange.Shared.honest D z w.1 w.2.2 u v r (0 : Fin (d.P+1))
  let g := Restore.rest d (prior d e z) (before d e w) u r
  let merge := fun b ys => (pure (insert d e (Restore.joinAll d u v cd ys) b) : ProbComp (Visible.Full D))
  refine EvalDistEq.trans ?_ ((EvalDistEq.bind_bind_swap f g merge).trans ?_)
  · change (Restore.joinAll D u v cd <$> (f >>= fun b =>
      Fin.cons (α := Exchange.Shared.Local D) b <$> g)) =ᵈ _
    rw [map_bind]
    refine EvalDistEq.bind_right f fun b => ?_
    erw [Functor.map_map, map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right g fun ys => ?_
    change (pure (Restore.joinAll D u v cd (Fin.cons (α := Exchange.Shared.Local D) b ys)) :
      ProbComp (Visible.Full D)) =ᵈ _
    erw [pack d e u v cd b ys]
  · refine EvalDistEq.bind_right g fun ys => ?_
    change (f >>= fun b => merge b ys) =ᵈ (insert d e (Restore.joinAll d u v cd ys) <$> f)
    erw [map_eq_bind_pure_comp]
    rfl

theorem projection :
    erase d e <$> (D).protocol.honest () (z,pk) w =ᵈ
      d.protocol.honest () (prior d e z,pk) (before d e w) := by
  refine ((real_law d e z pk w).map (erase d e)).trans ?_
  refine EvalDistEq.trans ?_ (start_law d e z pk w)
  rw [map_bind,map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right _ fun t => ?_
  let v := showOld d e z w t
  let f := Exchange.Shared.honest D z w.1 w.2.2 t.1 v.2.1 t.2.1 (0 : Fin (d.P+1))
  change erase d e <$> (insert d e v <$> f) =ᵈ pure v
  erw [Functor.map_map,map_eq_bind_pure_comp]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const f (pure v))
  refine EvalDistEq.bind_right f fun b => ?_
  simp only [Function.comp_def,erase_insert]
  rfl

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
