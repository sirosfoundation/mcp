-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixLive
import DeviceBinding.SharpMixController
import DeviceBinding.SharpMixProjection

/-! Both experiments resume with the observer’s public state. Only the private controller creates holder keys. -/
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

variable [DecidableEq (Address L N D)] {n : ℕ} {S : Type} (a : Schedule L N D k n Raw S)
local notation "P" => channel p pm pol
open Socket.Credential.Exposure (serve)
noncomputable def actual (m : Item L Raw) (r : Option Signature) (j : PluginNonce × Exposure.Tbl L N D) :=
  serve (live p hash pm cyclic x pol m r) (some j.1) j.2
noncomputable def publicShow (m : Item L Raw) (j : PluginNonce × Exposure.Tbl L N D) :=
  serve (sim p hash pm cyclic pol m) (some j.1) j.2
noncomputable def execute :=
  Tree.play (sign p x pol) (actual p hash pm cyclic x pol) Tree.snapshot
    (plan p pm pol a) (fun _ => none) []
noncomputable def before :=
  Tree.charge (sign p x pol) (actual p hash pm cyclic x pol)
    (fun _ q => (occupied q.2 : ℝ≥0∞) / blsOrder) (plan p pm pol a) (fun _ => none)

def space := a.cap.reads + 4 * a.cap.shows
noncomputable def maximum :=
  ((a.cap.shows * a.cap.reads + 4 * a.cap.shows.choose 2 : ℕ) : ℝ≥0∞) / blsOrder
theorem resources (setup : Setup p x) :
    before p hash pm cyclic x pol a ≤ maximum a ∧
    ∀ z ∈ support (execute p hash pm cyclic x pol a), CacheSize z.1.2.1 (space a) ∧
      MultiUser.Proven (sign p x pol) z.2 := by
  have H := (world p hash pm cyclic x pol setup).resources (game p pm pol a) 0
    ⟨[],le_rfl,fun _ h => by contradiction⟩
  unfold Port.World.peak at H
  simp only [Nat.zero_add] at H
  exact ⟨H.1,fun z hz => ⟨(H.2 z hz).1,(H.2 z hz).2.1⟩⟩

end DeviceBinding.SharpVec.WithPm.Mixed
