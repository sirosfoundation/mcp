-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayReachable
import DeviceBinding.SharpKeyedExactBound

/-! A supported success of the actual public reader on a fixed eligible
draw, before lifting through a pre-nonce issuing branch. Reading the
credential and opening does not require the log. Delivery additionally
uses the log premises of the issuer game. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) [DecidableEq Address]
    (x : BLSScalar) (ready : Eligible p d w r.t r.rho x)

local notation "P" => threeCalls p d n hash cyclic w r
local notation "T" => trial p d n hash (fun _ => none) P 3
local notation "O" => original p d n hash (fun _ => none) P

include ready

theorem report_reached :
    ∃ (z : Decor) (s : Siblings), ((z,some s),4) ∈ support T ∧ z ∈ support O ∧
      Accepted p d n hash x z ∧ Native p d n hash z.1 s ∧
      Keyed.submit p d n hash (z,some s) = some (.credential w r.rho) ∧
      Keyed.Valid p d n hash z.1 s x w r.rho := by
  obtain ⟨z,s,mem,orig,acc,pairs⟩ := joint_reached p d n hash cyclic w r x ready
  exact ⟨z,s,mem,orig,acc,pairs,
    Keyed.honest_valid p d n hash cyclic w r x _ ready mem rfl⟩

variable {Raw : Type} (policy : Honest.Policy Raw) (log : Honest.Online.Log Raw)
    (logged : ∀ a ∈ log, Honest.Logged p x policy a.raw a.input.1 a)
    (mem : Keyed.subject p w ∈ Honest.Online.inputs log)

include logged mem

theorem delivery_reached :
    ∃ (z : Decor) (s : Siblings), ((z,some s),4) ∈ support T ∧ z ∈ support O ∧
      Accepted p d n hash x z ∧ Native p d n hash z.1 s ∧
      Keyed.ExactDelivery p d n hash w r x policy log (z,some s) ∧
      Keyed.submit p d n hash (z,some s) = some (.credential w r.rho) ∧
      Keyed.Valid p d n hash z.1 s x w r.rho := by
  obtain ⟨z,s,hz,orig,acc,pairs,report⟩ := report_reached p d n hash cyclic w r x ready
  have E := Keyed.exact_iff p d n hash cyclic w r x policy log ready logged mem hz
  exact ⟨z,s,hz,orig,acc,pairs,E.mpr ⟨s,rfl,pairs⟩,report⟩

theorem delivery_rate :
    Pr{let z ← T}[Accepted p d n hash x z.1.1 ∧
      Keyed.ExactDelivery p d n hash w r x policy log z.1] = HonestRun.hitRate := by
  refine Eq.trans ?_ (HonestRun.hits p d n hash cyclic w r x ready)
  refine prEvent_congr_of_support _ _ _ fun z hz => ?_
  exact (and_iff_right (three_pass p d n hash cyclic w r _ x ready z hz)).trans
    (Keyed.exact_iff p d n hash cyclic w r x policy log ready logged mem hz)

end DeviceBinding.SharpDate.Replay
