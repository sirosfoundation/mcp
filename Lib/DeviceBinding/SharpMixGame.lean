-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixRecords
import DeviceBinding.SharpMixService

/-! The full pre-challenge prefix carries all original responses, including failed attempts. The prover receives only the terminal strategy state and the oracle interface. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)
variable [DecidableEq (Address L N D)] {n : ℕ} {S T : Type}
    [SampleableType T] (a : Schedule L N D k n Raw S)
    (encode : T → PluginNonce)
    (P : Config L N D → S → T →
      OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)
local notation "Ch" => channel p pm pol
local notation "ReadyRun" => execute p hash pm cyclic x pol a
local notation "J" => (game p pm pol a)
local notation "Stop" => (fun z : (Ch).End (Memory n S) =>
  afterClient p hash pm encode P q (Memory.publicState (Prod.fst z)) (Prod.fst (Prod.snd z)))
local notation "Pub" => publicShow p hash pm cyclic pol
local notation "Plan" => plan p pm pol a

abbrev Audit (L N D k n : ℕ) (Raw : Type) :=
  List (PluginNonce × Exposure.Tbl L N D ×
    Option (Option (Socket.Credential.Exposure.Output (Hash L N D) FieldWord (Out L N D k)) × Exposure.Tbl L N D)) ×
  Diary n L Raw
noncomputable def startGame : ProbComp
    (S × Exposure.Tbl L N D × Audit L N D k n Raw × Log L Raw) :=
  (fun z => (z.1.1.publicState,z.1.2.1,(z.1.2.2,z.2),rows p pol z.2)) <$> ReadyRun
local notation "I" => startGame p hash pm cyclic x pol a
local notation "Keys" => (fun t => key p (encode t) hash pm)
local notation "Settings" => (fun t => setting p (encode t) hash pm)
noncomputable def retained := Blocks.trial Keys I (P p) Settings slots q
noncomputable def original := Blocks.original Keys I (P p)
theorem valid (setup : Setup p x) {v} (h : v ∈ support I) :
    CacheSize v.2.1 (space a) ∧ v.2.2.2 = rows p pol v.2.2.1.2 ∧
    MultiUser.Proven (sign p x pol) v.2.2.1.2 ∧
    ∀ r ∈ v.2.2.2, Logged p x pol r.raw r.input.1 r := by
  rw [startGame,support_map] at h
  obtain ⟨z,hz,rfl⟩ := h
  have H := (resources p hash pm cyclic x pol a setup).2 z hz
  exact ⟨H.1,rfl,H.2,recorded p x pol H.2⟩

end DeviceBinding.SharpVec.WithPm.Mixed
