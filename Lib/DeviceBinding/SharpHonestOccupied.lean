-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestContact
import DeviceBinding.SharpReplayProvenance

/-! A cached query fixes the proof of that role on a frozen wallet
tape. Every retained sibling would be a proof from a genuine rerun on
the same tape. It therefore cannot differ in the required challenge.
This is a property of this replay and says nothing about other readers. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

open OracleComp OracleSpec Socket.Credential Socket.Credential.BbsSharp

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Draw d)
    [DecidableEq Address] (start : Table)

local notation "Q" => queries p d n hash cyclic w r
local notation "P" => Replay.threeCalls p d n hash cyclic w r
local notation "A" => Replay.respond p d n hash cyclic w r
local notation "V" => Replay.setting p d n hash
local notation "T" => Replay.trial p d n hash start P 3
local notation "R" => Replay.full p d n hash start P 3

omit [DecidableEq Address] in
theorem one_word (a : Replay.Words) (i : Fin 3) :
    (V).proof i (A a,a) = (V).proof i (A (fun _ => a i),fun _ => a i) := by
  fin_cases i <;> rfl

omit [DecidableEq Address] in
theorem changed_proof (o : Replay.Decor) (π : ∀ i, Replay.Proofs i)
    (ok : Replay.Native p d n hash o.1 (Replay.siblings π)) (i : Fin 3) :
    (V).proof i o ≠ π i := by
  intro eq
  let f := front p d n hash o.1.points
  fin_cases i
  · have h : o.1.holder = (π 0).1 := congrArg Prod.fst eq
    exact ok.holder.2.2.2 (congrArg ((holderCompact f.statement).chal f.statement) h)
  · have h : o.1.validity = (π 1).1 := congrArg Prod.fst eq
    exact ok.validity.2.2.2 (congrArg ((compact f.statement).chal f.statement) h)
  · have h : o.1.date = (π 2).1 := congrArg Prod.fst eq
    exact ok.datePair.2.2.2 (congrArg ((d.fs p.pg).chal f.dateView) h)

theorem forced_proof (i : Fin 3) (a : FieldWord) (hit : start (Q i) = some a)
    {u} (hu : u ∈ support R) :
    (V).proof i u.1.1.1 = (V).proof i (A (fun _ => a), fun _ => a) := by
  have pos : (Replay.keep u.1,u.2) ∈ support T := by
    rw [Replay.trial,support_map]
    exact ⟨u,hu,rfl⟩
  have eq : u.1.1.1.2 i = a := (forced_reply p d n hash cyclic w r start i a).mpr hit _ pos
  obtain ⟨b,hb⟩ := Replay.fixed_original p d n hash cyclic w r start hu
  rw [hb] at eq ⊢
  change b i = a at eq
  rw [one_word p d n hash cyclic w r b i,eq]

theorem occupied_none (i : Fin 3) (hit : start (Q i) ≠ none)
    {z} (hz : z ∈ support T) : z.1.2 = none := by
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hit
  rw [Replay.trial,support_map] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  change u.1.2.map (fun v => Replay.siblings v.2) = none
  cases hs : u.1.2 with
  | none => rfl
  | some t =>
    obtain ⟨o,π⟩ := t
    exfalso
    have pos : (Replay.keep u.1,u.2) ∈ support T := by
      rw [Replay.trial,support_map]
      exact ⟨u,hu,rfl⟩
    have got : (Replay.keep u.1).2 = some (Replay.siblings π) := by
      simp only [Replay.keep,hs,Option.map_some]
    have native := Replay.supported p d n hash start P 3 pos got
    obtain ⟨y,hy,eq⟩ := Replay.sibling_supported V Replay.slots (3+3)
      (simulateQ (cacheFirst start) (Replay.augmented p d n hash P)) hu hs i
    apply changed_proof p d n hash u.1.1.1 π native i
    rw [eq]
    exact (forced_proof p d n hash cyclic w r start i a ha hu).trans
      (forced_proof p d n hash cyclic w r start i a ha hy).symm

theorem occupied_miss (i : Fin 3) (hit : start (Q i) ≠ none) :
    Pr{let z ← T}[¬ Replay.Found p d n hash z.1.1 z.1.2] = 1 := by
  apply prEvent_eq_one_of_forall_mem_support
  intro z hz
  rw [occupied_none p d n hash cyclic w r start i hit hz]
  simp [Replay.Found]


end DeviceBinding.SharpDate.Honest
