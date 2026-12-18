-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeFixed

/-! The marker prover makes no reads. Its verifier still issues all three
tagged queries before the decoded wallet stop discards those updates.
On a release, the verifier repeats the wallet's three reads in the
same cache. The bounds below count attempted oracle queries. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (dummy : Packet) (rnd : Honest.Draw d)

local notation "A" => Replay.augmented p d n hash
local notation "M" => stop dummy
local notation "K" => Replay.key p d n hash M
local notation "P" => Replay.threeCalls p d n hash cyclic w rnd
local notation "Q" => Honest.queries p d n hash cyclic w rnd
local notation "F" => Replay.respond p d n hash cyclic w rnd

theorem marker_queries :
    A (pure M) = (do
      let words ← WordReader.collect K
      pure (M,words)) := by
  rw [Replay.augmented,Decoration.append,pure_bind]

theorem live_queries :
    A P = (do
      let words ← WordReader.collect Q
      let checks ← WordReader.collect Q
      pure (F words,checks)) := by
  simp only [Replay.augmented,Decoration.append,Replay.threeCalls,bind_assoc,pure_bind,
    Replay.respond_key]

theorem marker_calls :
    IsQueryBoundP (pure M : Replay.Prover) (· matches .inr _) 0 ∧
    IsQueryBoundP (A (pure M)) (· matches .inr _) 3 ∧
    ¬ IsQueryBoundP (A (pure M)) (· matches .inr _) 2 := by
  simp [marker_queries,WordReader.collect,Star.seqFin,WordReader.ask,
    isQueryBoundP_query_bind_iff]

theorem live_calls :
    IsQueryBoundP (A P) (· matches .inr _) 6 ∧
    ¬ IsQueryBoundP (A P) (· matches .inr _) 5 := by
  simp [live_queries,WordReader.collect,Star.seqFin,WordReader.ask,
    isQueryBoundP_query_bind_iff]

variable [DecidableEq Address] (prior : Honest.Table)
local notation "S" => StateT.run (simulateQ roImpl (A (pure M))) prior
local notation "L" => StateT.run (simulateQ roImpl (A P)) prior

private theorem update_eq (keys : Fin 3 → Address) {z : Replay.Words × Honest.Table}
    (hz : z ∈ support ((simulateQ roImpl (WordReader.collect keys)).run prior)) :
    z.2 = Honest.updateThree prior keys z.1 := by
  have present := (WordReader.collect_run_support keys prior hz).1
  funext j
  unfold Honest.updateThree
  split
  · rename_i h
    rw [h,present]
  split
  · rename_i h
    rw [h,present]
  split
  · rename_i h
    rw [h,present]
  rename_i h₀ h₁ h₂
  rw [WordReader.steps] at hz
  simp only [Star.seqFin,StateT.run_bind,StateT.run_pure,bind_assoc,pure_bind,
    mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := hz
  exact ((PSDate.Config.step_data _ _ hc).2.2 j h₂).trans
    (((PSDate.Config.step_data _ _ hb).2.2 j h₁).trans
      ((PSDate.Config.step_data _ _ ha).2.2 j h₀))

theorem marker_table :
    S = (fun o => (o,Honest.updateThree prior K o.2)) <$>
      Replay.original p d n hash prior (pure M) := by
  simp only [marker_queries,Replay.original,Decoration.original,simulateQ_pure,
    StateT.run_pure,pure_bind,simulateQ_bind,StateT.run_bind,map_bind,map_pure]
  rw [← WordReader.steps K]
  apply OracleComp.bind_congr_of_forall_mem_support _
  intro z hz
  rw [update_eq prior K hz]

theorem marker_support {z} (hz : z ∈ support S) :
    z.1.1 = M ∧ z.2 = Honest.updateThree prior K z.1.2 ∧
    Honest.Preserves prior z.2 ∧ ∀ j, z.2 (K j) = some (z.1.2 j) := by
  rw [marker_queries,simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at hz
  obtain ⟨y,hy,hz⟩ := hz
  simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at hz
  subst z
  have step := WordReader.collect_run_support K prior hy
  exact ⟨rfl,update_eq prior K hy,step.2,step.1⟩

theorem live_table :
    L = (do
      let z ← (simulateQ roImpl (WordReader.collect Q)).run prior
      pure ((F z.1,z.1),z.2)) := by
  simp only [live_queries,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure]
  apply OracleComp.bind_congr_of_forall_mem_support _
  intro z hz
  rw [WordReader.collect_run_cached Q z.2 z.1 (WordReader.collect_run_support Q prior hz).1,
    pure_bind]

theorem live_wallet (go : Honest.keep p w rnd.t rnd.rho = true) :
    (fun z => (some z.1.1,z.2)) <$> L = Honest.readPacket p d n hash cyclic w prior rnd := by
  rw [live_table,Honest.read_steps p d n hash cyclic w rnd prior go,map_bind]
  simp only [map_pure]

end DeviceBinding.SharpDate.Bridge
