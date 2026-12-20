-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedCoreRestore

/-! # Inserting one predicate behind the core

Core slot zero stays fixed. The added predicate is first among predicates.
Deleting its setup and its output preserves all old coordinates in order. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {n : ℕ} {H A : Type} {S : Fin n → Type}

def push (old : Parameters (Slots H S)) (a : A) :
    Parameters (Slots H (Slots A S)) :=
  Fin.cons (α := Slots H (Slots A S)) (old 0)
    (Fin.cons (α := Slots A S) a (fun i => old i.succ))

def drop (v : Parameters (Slots H (Slots A S))) :
    Parameters (Slots H S) :=
  Fin.cons (α := Slots H S) (v 0) (fun i => v i.succ.succ)

theorem drop_push (old : Parameters (Slots H S)) (a : A) :
    drop (push old a) = old := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem read_push (old : Parameters (Slots H S)) (a : A) :
    push old a (0 : Fin (n+1)).succ = a := by
  rfl

theorem push_packed (h : H) (a : A) (s : Parameters S) :
    push (Fin.cons (α := Slots H S) h s) a =
      Fin.cons (α := Slots H (Slots A S)) h (Fin.cons (α := Slots A S) a s) := by
  rfl

theorem drop_law (p : ProbComp (Parameters (Slots H S)))
    (f : Parameters (Slots H S) → ProbComp A) :
    drop <$> (do let s ← p; push s <$> f s) =ᵈ p := by
  rw [map_bind]
  refine EvalDistEq.trans ?_ (show p >>= pure =ᵈ p by rw [bind_pure])
  refine EvalDistEq.bind_right _ fun s => ?_
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,drop_push]
  exact EvalDistEq.bind_const (f s) (pure s)
end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
