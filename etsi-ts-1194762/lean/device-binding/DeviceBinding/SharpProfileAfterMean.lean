-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileAfterContract

/-! Expose only the conditional contact probability in the price.
No conditioning on acceptance or the choice of a particular key. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace AfterKey

variable {Raw I H T : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (read : Parameters → ProbComp (H × Table)) (coins : ProbComp T)
    (prepare : T → Parameters → H × Table)

    (r : Rules) (i : Inputs Raw) [DecidableEq Address]
local notation "S" => scope r prepare
local notation "U" => Prefix.scope r
local notation "W" => runs draw reg read r i
local notation "Real" => realView draw reg read r i
local notation "Sim" => publicView draw reg read r
local notation "D" => tv Real Sim
local notation "Hot" => Prefix.contact r i
local notation "Y" => Prefix.accepts r i
local notation "G" => Prefix.returns r i
local notation "A" => (1 - Honest.fee)^3
local notation "E" => Replay.HonestRun.hitRate
variable (law : ∀ p, read p =ᵈ (fun t => prepare t p) <$> coins)
    (ok : admitted reg (Prefix.scope r (fun _ => none)) i)
include law ok

theorem price : D = average coins (fun t =>
    Pr{let z ← Capped.play draw reg (S t) i}[touched (S t) i z]) := by
  let : MeasurableSpace T := ⊤
  rw [exact_loss draw reg read coins prepare r i law ok,
    (run_law draw reg read coins prepare r i law).prEvent_eq,
    prEvent_bind_eq_tsum,average,lintegral_evalDist_eq_tsum]
  simp only [prEvent_map]
  rfl

end AfterKey

end DeviceBinding.SharpDate.Profile
