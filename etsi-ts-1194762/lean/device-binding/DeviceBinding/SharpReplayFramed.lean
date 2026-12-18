-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayDelivered
import DeviceBinding.SharpKeyedExplains

/-! The exact public return and the scored composition witness occur in
a common phase-two trial. The scan chooses a successful issuance for the
same holder point and message. A singleton log identifies that record. -/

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



variable {Raw : Type} (policy : Honest.Policy Raw) (log : Honest.Online.Log Raw)

omit [DecidableEq Address] in
theorem record_of_exact {y : Saved}
    (exact : Keyed.ExactDelivery p d n hash w r x policy log y) :
    ∃ a, Keyed.Record p x policy log w a := by
  obtain ⟨⟨_,u,t,a,_,_,report,_,row⟩,result⟩ := exact
  have E := Option.some.inj (report.symm.trans result)
  cases E
  exact ⟨a,row⟩

variable (logged : ∀ a ∈ log, Honest.Logged p x policy a.raw a.input.1 a)
    (mem : Keyed.subject p w ∈ Honest.Online.inputs log)

include logged mem ready in
theorem frame_reached :
    ∃ (z : Decor) (s : Siblings), ((z,some s),4) ∈ support T ∧ z ∈ support O ∧
      Accepted p d n hash x z ∧ Native p d n hash z.1 s ∧
      Keyed.ExactDelivery p d n hash w r x policy log (z,some s) ∧
      Keyed.Framed p d n hash x policy log (z,some s) ∧
      Keyed.Valid p d n hash z.1 s x w r.rho ∧
      ∃ a, Keyed.Record p x policy log w a := by
  obtain ⟨z,s,trialMem,orig,acc,pairs,delivery,_,valid⟩ :=
    delivery_reached p d n hash cyclic w r x ready policy log logged mem
  exact ⟨z,s,trialMem,orig,acc,pairs,delivery,
    Keyed.delivered_frame p d n hash x policy log _ acc delivery.1,valid,
    record_of_exact p d n hash w r x policy log delivery⟩

end DeviceBinding.SharpDate.Replay
