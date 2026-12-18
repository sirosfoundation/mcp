-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayWallet

/-! The three wallet reads and the original component of replay agree
on the same tape and arbitrary initial cache. The entire returned cache
can be recovered using the actual answers. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec Socket.Credential

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Draw d)

def retain (z : Result) : Option Replay.Decor :=
  z.1.map fun o => (o,total z.2 ∘ Replay.key p d n hash o)

variable [DecidableEq Address] (start : Table)

def updateThree (q : Fin 3 → Address) (a : Replay.Words) : Table :=
  fun j => if j = q 0 then some (a 0) else
    if j = q 1 then some (a 1) else
    if j = q 2 then some (a 2) else start j

def restore (z : Replay.Decor) : Result :=
  (some z.1, updateThree start (Replay.key p d n hash z.1) z.2)

local notation "Q" => queries p d n hash cyclic w r
local notation "A" => Replay.respond p d n hash cyclic w r
local notation "P" => Replay.threeCalls p d n hash cyclic w r
local notation "W" => readPacket p d n hash cyclic w start r
local notation "O" => Replay.original p d n hash start P

theorem read_steps (go : keep p w r.t r.rho = true) :
    W = (do let z ← (simulateQ roImpl (WordReader.collect Q)).run start
            pure (some (A z.1),z.2)) := by
  rw [readPacket,ite_eq_left go,WordReader.steps]
  simp only [Star.seqFin, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
  rfl

theorem restored (go : keep p w r.t r.rho = true) {z : Replay.Words × Table}
    (hz : z ∈ support ((simulateQ roImpl (WordReader.collect Q)).run start)) :
    restore p d n hash start (A z.1,z.1) = (some (A z.1),z.2) := by
  have hc := (WordReader.collect_run_support Q start hz).1
  have hs : (some (A z.1),z.2) ∈ support W := by
    rw [read_steps p d n hash cyclic w r start go,mem_support_bind_iff]
    exact ⟨z,hz,by simp⟩
  have old := (read_support p d n hash cyclic w r start hs).2.1
  simp only [restore, Replay.respond_key]
  refine Prod.ext rfl ?_
  funext j
  change updateThree start Q z.1 j = z.2 j
  unfold updateThree
  split
  · rename_i h
    rw [h]
    exact (hc 0).symm
  split
  · rename_i h
    rw [h]
    exact (hc 1).symm
  split
  · rename_i h
    rw [h]
    exact (hc 2).symm
  · rename_i h₀ h₁ h₂
    exact (old j h₀ h₁ h₂).symm

theorem read_original (go : keep p w r.t r.rho = true) :
    W = restore p d n hash start <$> O := by
  rw [read_steps p d n hash cyclic w r start go,Replay.three_law,map_bind]
  apply OracleComp.bind_congr_of_forall_mem_support _
  intro z hz
  rw [map_pure,restored p d n hash cyclic w r start go hz]

theorem retain_original (go : keep p w r.t r.rho = true) :
    retain p d n hash <$> W = some <$> O := by
  rw [read_steps p d n hash cyclic w r start go,Replay.three_law,map_bind,map_bind]
  apply OracleComp.bind_congr_of_forall_mem_support _
  intro z hz
  have hc := (WordReader.collect_run_support Q start hz).1
  have eq : total z.2 ∘ Q = z.1 := funext (fun i => total_extends z.2 _ _ (hc i))
  simp only [map_pure,retain,Option.map_some,Replay.respond_key,eq]

theorem packet_original (go : keep p w r.t r.rho = true) :
    Prod.fst <$> W = (fun z => some z.1) <$> O := by
  rw [read_original p d n hash cyclic w r start go,Functor.map_map]
  rfl


end DeviceBinding.SharpDate.Honest
