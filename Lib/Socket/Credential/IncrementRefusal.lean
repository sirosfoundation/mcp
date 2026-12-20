-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IncrementExample
import Socket.Credential.IncrementPrivacy

/-! # A visible refusal does not erase the old response

On either request the retained honest view has its old law jointly
with the added setup bit and the visible optional response. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Exchange.Shared
attribute [local instance] Description.msgEq


namespace Example
open OpeningBit

def output (v : Visible.Full both) : Visible.Full desc × Bool × Option Bool :=
  (erase desc second v,v.1.2 (1 : Fin 3),v.2.2 (1 : Fin 3))

theorem refusal_law (b : Bool) :
    output <$> both.protocol.honest () (requestTwo b,()) (bothWitness b) =ᵈ
      (do let v ← desc.protocol.honest () (item,()) witness
          let s ← $ᵗ Bool
          pure (v,s,if s then some b else none)) := by
  refine ((real_law desc second (requestTwo b) () (bothWitness b)).map output).trans ?_
  let k := fun (v : Visible.Full desc) => (do
    let s ← $ᵗ Bool
    pure (v,s,if s then some b else none) : ProbComp (Visible.Full desc × Bool × Option Bool))
  refine EvalDistEq.trans ?_ ((start_law desc second (requestTwo b) () (bothWitness b)).bind_left k)
  rw [map_bind,bind_map_left]
  refine EvalDistEq.bind_right _ fun t => ?_
  let v := showOld desc second (requestTwo b) (bothWitness b) t
  change output <$> (insert desc second v <$>
    packet ($ᵗ Bool) (fun (s : Bool) => pure (if s then some b else none))) =ᵈ k v
  erw [Functor.map_map]
  unfold packet
  erw [map_bind]
  refine EvalDistEq.bind_right ($ᵗ Bool) fun s => ?_
  simp only [map_pure,output,erase_insert]
  rfl

end Example

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
