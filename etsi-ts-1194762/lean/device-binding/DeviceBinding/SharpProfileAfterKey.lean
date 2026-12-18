-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileCap
import DeviceBinding.SharpProfilePrefixView

/-! Public randomized lookups after installation and before the
fresh nonce. The actual lookup receives only public parameters.
The auxiliary tape need never be published. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace AfterKey

variable {Raw I H T Y : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (read : Parameters → ProbComp (H × Table)) (coins : ProbComp T)
    (prepare : T → Parameters → H × Table)

abbrev Data (Y Raw H : Type) := (H × Table) × Registration Raw × BLSScalarˣ × Y

noncomputable def after (f : Registration Raw → BLSScalarˣ → Table → ProbComp Y) :
    ProbComp (Data Y Raw H) := do
  let u ← draw
  let R := reg u
  let k ← keys
  let a ← read (R.parameters k)
  (fun y => (a,R,k,y)) <$> f R k a.2

def retain (t : T) (z : Registration Raw × BLSScalarˣ × Y) : Data Y Raw H :=
  (prepare t (z.1.parameters z.2.1),z)

noncomputable def byTape (f : Registration Raw → BLSScalarˣ → Table → ProbComp Y) :
    ProbComp (Data Y Raw H) := do
  let t ← coins
  retain prepare t <$> Sample.Setup.joint draw reg (fun R => do
    let k ← keys
    Prod.mk k <$> f R k (prepare t (R.parameters k)).2)

theorem order (law : ∀ p, read p =ᵈ (fun t => prepare t p) <$> coins)
    (f : Registration Raw → BLSScalarˣ → Table → ProbComp Y) :
    after draw reg read f =ᵈ byTape draw reg coins prepare f := by
  simp only [after,byTape,Sample.Setup.joint,map_bind,Functor.map_map]
  refine EvalDistEq.symm ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro u
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro k
  refine EvalDistEq.symm ?_
  refine (EvalDistEq.bind (law _) (fun _ => EvalDistEq.rfl)).trans ?_
  rw [bind_map_left]
  exact EvalDistEq.rfl

end AfterKey

end DeviceBinding.SharpDate.Profile
