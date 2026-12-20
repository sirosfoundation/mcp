-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpShowSingle

/-! A common draw may determine a set of possible prior contacts. Agreement off that event bounds the distance without conditioning on a successful release. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open MeasureTheory
theorem offEvent {Ω Y : Type} (coins : ProbComp Ω) (f g : Ω → ProbComp Y)
    (bad : Ω → Prop) (agree : ∀ r, ¬bad r → f r = g r) :
    Session.tv (coins >>= f) (coins >>= g) ≤ Pr{let r ← coins}[bad r] := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSpace Y := ⊤
  refine (measureETVDist_bind_bind_le_of_bad coins f g Measurable.of_discrete
    Measurable.of_discrete (bad := {r | bad r}) MeasurableSet.of_discrete 0
    (ae_evalDist_of_forall_mem_support coins (fun r _ h => ?_))).trans ?_
  · rw [agree r h,measureETVDist_self]
  · rw [← prEvent_eq_evalDist coins bad Measurable.of_discrete,zero_mul,add_zero]

end DeviceBinding.SharpVec.WithPm.OnePass
