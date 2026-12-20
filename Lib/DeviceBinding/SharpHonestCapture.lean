-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestReplay

/-! Lift the fixed-tape identity to the actual replay experiment. A
failed wallet guard neither queries the oracle nor attempts a replay.
The release branch retains both the original and the replay output. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec Socket.Credential

abbrev Captured := Result × Option Replay.Saved × ℕ

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Draw d)
    [DecidableEq Address] (start : Table)

local notation "Q" => queries p d n hash cyclic w r
local notation "A" => Replay.respond p d n hash cyclic w r
local notation "P" => Replay.threeCalls p d n hash cyclic w r
local notation "T" => Replay.trial p d n hash start P 3
local notation "W" => readPacket p d n hash cyclic w start r
local notation "O" => Replay.original p d n hash start P

def save (u : Replay.Saved × ℕ) : Captured :=
  (restore p d n hash start u.1.1,some u.1,u.2)

noncomputable def capture : ProbComp Captured :=
  if keep p w r.t r.rho then save p d n hash start <$> T
  else pure ((none,start),none,0)

local notation "C" => capture p d n hash cyclic w r start

theorem capture_original : Prod.fst <$> C =ᵈ W := by
  unfold capture
  split
  · rename_i go
    have law := Replay.original_law p d n hash start P 3
      (Replay.three_budget p d n hash cyclic w r)
    rw [read_original p d n hash cyclic w r start go]
    have full := law.map (restore p d n hash start)
    rw [Functor.map_map] at full ⊢
    exact full
  · rename_i stop
    rw [readPacket,ite_eq_right stop,map_pure]

theorem restored_reads (go : keep p w r.t r.rho = true)
    {o : Replay.Decor} (ho : o ∈ support O) :
    (∀ i, (restore p d n hash start o).2 (Replay.key p d n hash o.1 i) = some (o.2 i)) ∧
    retain p d n hash (restore p d n hash start o) = some o := by
  rw [Replay.three_law,mem_support_bind_iff] at ho
  obtain ⟨z,hz,ho⟩ := ho
  rw [support_pure,Set.mem_singleton_iff] at ho
  subst o
  have hc := (WordReader.collect_run_support Q start hz).1
  have eq : total z.2 ∘ Q = z.1 := funext (fun i => total_extends z.2 _ _ (hc i))
  rw [restored p d n hash cyclic w r start go hz]
  simp only [retain,Option.map_some,Replay.respond_key,eq]
  exact ⟨hc,True.intro⟩

theorem save_reads (go : keep p w r.t r.rho = true)
    {u : Replay.Saved × ℕ} (hu : u ∈ support T) :
    let z := save p d n hash start u
    (∀ i, z.1.2 (Replay.key p d n hash u.1.1.1 i) = some (u.1.1.2 i)) ∧
    retain p d n hash z.1 = some u.1.1 := by
  apply restored_reads p d n hash cyclic w r start go
  have law := Replay.original_law p d n hash start P 3
    (Replay.three_budget p d n hash cyclic w r)
  rw [← support_eq_of_evalDistEq law,support_map]
  exact ⟨u,hu,rfl⟩

theorem capture_reads {z : Captured} (hz : z ∈ support C) :
    retain p d n hash z.1 = z.2.1.map Prod.fst ∧
    (z.2.1 = none ↔ z.1.1 = none) ∧
    (z.2.1 = none → z.1.2 = start ∧ z.2.2 = 0) := by
  unfold capture at hz
  split at hz
  · rename_i go
    rw [support_map] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    exact ⟨(save_reads p d n hash cyclic w r start go hu).2,
      by simp [save,restore],by simp [save]⟩
  · rw [support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl⟩,fun _ => ⟨rfl,rfl⟩⟩


end DeviceBinding.SharpDate.Honest
