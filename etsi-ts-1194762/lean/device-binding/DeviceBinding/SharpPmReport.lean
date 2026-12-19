-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmViews
import DeviceBinding.SharpPmRate
import DeviceBinding.SharpPmSupport

/-! A public simulation of the report does not call the keyed test.
The real report runs that test on the packet with its four cached
replies. We retain both table restrictions even when no packet is sent. -/

namespace DeviceBinding.SharpVec.WithPm.Show
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Honest OracleComp OracleSpec ENNReal
variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p) (mask : Pseudonym.Openings BLSScalar k)

open DatePm
variable [DecidableEq (Address L N D)] (σ : Honest.Table L N D) (τ : Last.Table)
local notation "G" => p.bases.pg
local notation "F" => (prepared p n hash w r)
local notation "S" => (statement p n hash pm w r)
local notation "M" => (openings p pm w r)
local notation "Y" => Privacy.Observation L N D
local notation "Z" => Record L N D k

local notation "ny" => (nym p pm w)
local notation "E" => (display p n hash pm cyclic w σ τ)
variable (x : BLSScalar)

open SharpDate.Honest (fee)
abbrev Full (L N D k : ℕ) := Record L N D k × BlsG1 × Option (Out L N D k) × Option Bool

noncomputable def checked (o : Out L N D k) : Bool :=
  (setting p n hash pm).accepts o o.2 && keyedCheck p x o.1.packet.points

noncomputable def report (name : BlsG1) (z : Z) : Full L N D k :=
  let v := packet p n hash pm name z
  (z,name,v,v.map (checked p n hash pm x))

noncomputable def visible (name : BlsG1) (z : Z) : Full L N D k :=
  let v := packet p n hash pm name z
  (z,name,v,v.map fun _ => true)

noncomputable def observed : ProbComp (Full L N D k) := report p n hash pm x ny <$> E
noncomputable def publicView (seen : Fin D → BLSScalar) (name : BlsG1) :
    ProbComp (Full L N D k) :=
  visible p n hash pm name <$> simulator p n hash pm cyclic σ τ seen name

local notation "R" => (observed p n hash pm cyclic w σ τ x)

theorem score_law (ok : Valid p pm w x) {z : Z} (hz : z ∈ support E) :
    report p n hash pm x ny z = visible p n hash pm ny z := by
  by_cases h : release ny z ≠ none
  · obtain ⟨o,eq,valid,_⟩ := (display_support p n hash pm cyclic w σ τ x ok hz).2.2.2.mp h
    have chk : checked p n hash pm x o = true :=
      Bool.and_eq_true_iff.mpr ((decision p n hash pm x o).mp valid)
    simp only [report,visible,eq,Option.map_some,chk]
  · have abort : packet p n hash pm ny z = none := by rw [packet,not_not.mp h,Option.map_none]
    simp only [report,visible,abort,Option.map_none]

theorem public_exact (ok : Valid p pm w x) (fresh : Privacy.Clear p n hash cyclic w σ)
    (freshPm : ∀ f : Front L N D, ∀ t, τ (pm.payload (nativeAt n pm ny f) t) = none) :
    R =ᵈ publicView p n hash pm cyclic σ τ (Privacy.revealed p w) ny := by
  have law : R = visible p n hash pm ny <$> E := by
    rw [observed,map_eq_bind_pure_comp,map_eq_bind_pure_comp]
    exact bind_congr_of_forall_mem_support _ fun z hz =>
      congrArg pure (score_law p n hash pm cyclic w σ τ x ok hz)
  rw [law]
  exact (clear p n hash pm cyclic w σ τ x ok fresh freshPm).map _

theorem two (other : Honest.Credential L) (ok : Valid p pm w x)
    (ok' : Valid p pm other x) (seen : Privacy.revealed p w = Privacy.revealed p other)
    (same : ny = nym p pm other) :
    R =ᵈ observed p n hash pm cyclic other σ τ x := by
  unfold observed
  rw [same]
  exact (equal p n hash pm cyclic w σ τ x other ok ok' seen same).map _

theorem acceptance (ok : Valid p pm w x) :
    Pr{let v ← R}[v.2.2.2 = some true] = (1 - fee) ^ (N + 2) := by
  rw [observed,prEvent_map,← release_exact p n hash pm cyclic w σ τ x ok]
  refine prEvent_congr_of_support _ _ _ fun z hz => ?_
  rw [score_law p n hash pm cyclic w σ τ x ok hz]
  cases h : release ny z <;> simp [visible,packet,h]

end DeviceBinding.SharpVec.WithPm.Show
