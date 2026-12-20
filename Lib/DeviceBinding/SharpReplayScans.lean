-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayWallet

/-! The exact program run by positional replay on a fixed wallet tape.
On the empty table the first three calls are the only fresh reads. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

namespace HonestRun
open Rewinding

def scan (k : Fin 3 → Address) : OracleComp (VSpec Address FieldWord) Words :=
  seqFin fun i => liftM ((VSpec Address FieldWord).query (.inr ((),k i)))

theorem collect_scan (k : Fin 3 → Address) :
    simulateQ liftImpl
      (simulateQ (cacheFirst (fun _ => none)) (WordReader.collect (R := FieldWord) k)) =
    scan k := by
  simp only [WordReader.collect,WordReader.ask,seqFin,simulateQ_bind,simulateQ_pure,
    simulateQ_spec_query,cacheFirst,liftImpl,scan]


variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d)

local notation "A" => respond p d n hash cyclic w r
local notation "P" => threeCalls p d n hash cyclic w r
local notation "V" => setting p d n hash
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "B" => simulateQ (cacheFirst (fun _ => none)) (augmented p d n hash P)

theorem three_scans :
    proveVerify V B =
      (do let a ← scan Q
          let b ← scan Q
          let c ← scan Q
          pure ((A a,b),c)) := by
  simp only [proveVerify,liftProver,augmented,Decoration.append,threeCalls,
    simulateQ_bind,simulateQ_pure,collect_scan,bind_assoc,pure_bind]
  refine bind_congr fun a => ?_
  rw [respond_key]
  refine bind_congr fun b => ?_
  have hi : ∀ i, (V).hashOf i (A a,b) = Q i := fun i =>
    (hash_key p d n hash _ _ i).trans (congrFun (respond_key p d n hash cyclic w r a) i)
  exact congrArg (fun x => do let c ← scan x; pure ((A a,b),c)) (funext hi)

end HonestRun
end DeviceBinding.SharpDate.Replay
