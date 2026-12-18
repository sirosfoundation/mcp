-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRowLive
import DeviceBinding.SharpReplayNonceContactLive

/-! A supported genuine release touching the fixed old DATE cell.
The earlier nonce and reply are fixed before the new issuer and nonce draws. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session
open Sampled Honest.Online
namespace Row

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32) (word : FieldWord)
local notation "P" => Fixture.sharp b
local notation "D" => Fixture.request
local notation "N" => Replay.nonce32 m
local notation "W" => Fixture.tag b
local notation "R" => PairTest.registration b
local notation "I" => PairTest.first b
local notation "J" => PairTest.second b
variable [DecidableEq Address]
local notation "S" => scope b hash m word
local notation "T" => initial b hash m word

omit [DecidableEq Address] in
theorem fixtureCyclic : Function.Bijective (fun z : BLSScalar => z • (P).pg.Y1) := b.cyclic

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

omit [DecidableEq Address] in
theorem supported_draw : draw ∈ support (Honest.draws D) := by
  unfold Honest.draws
  iterate 4
    rw [mem_support_bind_iff]
    refine ⟨1,mem_support_uniformSample _,?_⟩
  rw [mem_support_bind_iff]; refine ⟨fun _ => 1,mem_support_uniformSample _,?_⟩
  rw [mem_support_bind_iff]; refine ⟨1,mem_support_uniformSample _,?_⟩
  rw [mem_support_bind_iff]; refine ⟨0,mem_support_uniformSample _,?_⟩
  rw [support_pure,Set.mem_singleton_iff]
  rfl

theorem hits_cell : Hit P D N hash (fixtureCyclic b) W T draw := by
  have h := Fixture.ready b
  refine ⟨decide_eq_true ⟨smul_ne_zero h.blind h.issued.holderBase,h.point⟩,2,?_⟩
  change (T (cell b hash m)).isSome
  rw [present]
  rfl

theorem released_contact :
    ∃ z ∈ support (released N <$> observed P D N hash (fixtureCyclic b) W 1 T),
      z.1 = some N ∧ Exact.contact P D hash T z := by
  have pos : 0 < Pr{let z ← released N <$> observed P D N hash (fixtureCyclic b) W 1 T}[
      Exact.contact P D hash T z] := by
    rw [Exact.contact_mass]
    exact (prEvent_pos_iff _ _).mpr ⟨draw,supported_draw,hits_cell b hash m word⟩
  obtain ⟨z,hz,ok⟩ := (prEvent_pos_iff _ _).mp pos
  refine ⟨z,hz,?_,ok⟩
  rw [support_map] at hz
  obtain ⟨_,_,rfl⟩ := hz
  rfl

theorem signing_contact :
    ∃ z ∈ support (view (Raw := ℕ) P D hash 1 <$>
      Honest.trial P D hash (fixtureCyclic b) 1 Honest.fixturePolicy 1 b.g 1 (nonce P) T),
      z.1 = some N ∧ Exact.contact P D hash T z := by
  obtain ⟨a,hs,hc⟩ := (Honest.fixture_calls b).1
  obtain ⟨z,hz,hn,hit⟩ := released_contact b hash m word
  refine ⟨z,?_,hn,hit⟩
  rw [trial_eq,map_bind,mem_support_bind_iff]
  refine ⟨1,mem_support_uniformSample _,?_⟩
  unfold attempt
  rw [hs]
  dsimp only
  rw [after_eq,joined,mem_support_bind_iff]
  refine ⟨N,?_,?_⟩
  · rw [nonce,support_map]
    exact ⟨m,mem_support_uniformSample _,rfl⟩
  · rw [hc]
    exact hz

end Row
end DeviceBinding.SharpDate.Privacy
