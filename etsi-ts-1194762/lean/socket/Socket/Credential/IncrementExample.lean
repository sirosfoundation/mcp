-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IncrementFamily
import Socket.Credential.OpeningBit

/-! # A second predicate using the opening slot of OpeningBit

Both predicates select the same slot. A public Boolean must equal an auxiliary
bit. A second independent setup bit decides whether the new proof visibly
fails. In neither case is the original proof hidden. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Exchange.Shared
attribute [local instance] Description.msgEq

namespace Example

open OpeningBit

def second : Extra desc where
  width := 1
  Public := Bool
  Aux := Bool
  S := Bool
  Y := Option Bool
  test _ b _ a := a = b
  alg := {
    setup := $ᵗ Bool
    check _ s x y := s = true ∧ y = some x.input
    prove s _ _ w := pure (if s then some w.2 else none)
    simulated := $ᵗ Bool
    simulate s _ x := pure (if s then some x.input else none) }

abbrev both := install desc second

def requestTwo (b : Bool) : Stmt both where
  context := ()
  disclosed := []
  committed := id
  pick := Fin.cases id (fun _ => id)
  input := Fin.cases b (fun _ => ())
  unique := Function.injective_id
  distinct := List.nodup_nil
  disjoint := by simp
  subset := by
    intro i
    cases i using Fin.cases with
    | zero => exact Function.injective_id
    | succ j => exact Function.injective_id

def bothWitness (b : Bool) : Visible.Witness both :=
  (fun _ => (),(),Fin.cases b (fun _ => ()))

theorem shared (b : Bool) : (requestTwo b).pick (0 : Fin 2) (0 : Fin 1) = (requestTwo b).pick (1 : Fin 2) (0 : Fin 1) := rfl

theorem eligible (b : Bool) :
    both.task.relation () (requestTwo b,()) (bothWitness b) := by
  refine ⟨trivial,fun _ h => False.elim (List.not_mem_nil h),?_⟩
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => trivial

theorem second_private :
    (pluginSystems both.c both.phi both.plugins (0 : Fin 2)).proof.Private 0 := by
  intro u x w ok
  have E : w.2 = x.input := ok.2
  change distance (packet ($ᵗ Bool) (fun s => pure (if s then some w.2 else none)))
    (packet ($ᵗ Bool) (fun s => pure (if s then some x.input else none))) ≤ 0
  rw [E,distance_self]

end Example

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
