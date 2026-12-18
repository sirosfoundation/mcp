-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCachePrice
import DeviceBinding.SharpReplayCharge
import DeviceBinding.SharpHonestCacheProjection
import DeviceBinding.SharpSetupLaw

/-! The scoring experiment may keep the full pre-nonce state. Erasing
that extra record recovers the existing trials, including failed ones. -/

namespace DeviceBinding.SharpDate.Keyed.Sample.Recorded
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online
open ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw St N I : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (V : Strategy Raw St N) [DecidableEq Address] [SampleableType N]
    (q₂ : ℕ) (limit : Option ℕ)
local notation "T" => Setup.trial draw reg V q₂ limit
local notation "O" => Setup.reference draw reg V

noncomputable def trials :=
  Setup.joint draw reg (fun R => full R V q₂ limit)

noncomputable def reference := Setup.joint draw reg (fun R => plain R V)

noncomputable def hits :=
  Pr{let z ← reference draw reg V}[contact z.1 V z.2]

local notation "F" => trials draw reg V q₂ limit
local notation "P" => reference draw reg V
local notation "C" => hits draw reg V
local notation "A" => reporterAt V q₂ limit

theorem trial_law : (fun z => (z.1,z.2.2)) <$> F =ᵈ T := by
  rw [trials,Setup.trial,Setup.joint,Setup.joint,map_bind]
  apply EvalDistEq.bind_right
  intro u
  have E := (full_proj (reg u) V q₂ limit).map (Prod.mk (reg u))
  rw [Functor.map_map] at E ⊢
  exact E

theorem reference_law : (fun z => (z.1,z.2.2)) <$> P =ᵈ O := by
  rw [reference,Setup.reference,Setup.joint,Setup.joint,map_bind]
  apply EvalDistEq.bind_right
  intro u
  have E := (plain_proj (reg u) V).map (Prod.mk (reg u))
  rw [Functor.map_map] at E ⊢
  exact E

theorem enrollment :
    (fun z => (z.1,z.2.2.1,z.2.1.1,z.2.1.2,z.2.2.2.1)) <$> P =ᵈ
      Setup.joint draw reg (fun R => R.beginRun V.client) := by
  rw [reference,Setup.joint,Setup.joint,map_bind]
  apply EvalDistEq.bind_right
  intro u
  have E := (prefix_law (reg u) V).map (Prod.mk (reg u))
  rw [Functor.map_map] at E ⊢
  exact E

theorem count [Fintype N] (m : ℕ) (sm : ∀ u, Price (reg u) V m) :
    C ≤ (m : ℝ≥0∞) / Fintype.card N := by
  rw [hits,reference,Setup.joint]
  apply prEvent_bind_le_of_forall_le
  intro u
  rw [prEvent_map]
  exact price (reg u) V m (sm u)

variable (phase : ∀ u p, (reg u).Installed p → ∀ st n,
    IsQueryBoundP (V.prover p st n) (fun a => a.isRight = true) q₂)
include phase

theorem joint :
    (fun z => (z.1,z.2.1,forget z.2.2)) <$> F =ᵈ P := by
  rw [trials,reference,Setup.joint,Setup.joint,map_bind]
  apply EvalDistEq.bind_right
  intro u
  have E := (preserved (reg u) V q₂ limit (phase u)).map (Prod.mk (reg u))
  rw [Functor.map_map] at E ⊢
  exact E

noncomputable def penalty (q : ℕ) (cut : Option ℕ) : ℝ≥0∞ :=
  Replay.loss q + match cut with | none => 0 | some t => Replay.tail q t

theorem no_pairs :
    Pr{let z ← T}[NoPairs z.1 V z.2] ≤ C + penalty q₂ limit := by
  rw [Setup.trial,hits,reference,Setup.joint,Setup.joint]
  let f := fun u => Prod.mk (reg u) <$> play (reg u) V q₂ limit
  let g := fun u => Prod.mk (reg u) <$> plain (reg u) V
  have check (u : I) (_ : u ∈ support draw) :
      Pr{let z ← f u}[NoPairs z.1 V z.2] ≤
        Pr{let z ← g u}[contact z.1 V z.2] + penalty q₂ limit + Pr{let _ ← g u}[False] := by
    unfold f g
    rw [prEvent_map,prEvent_map,← (full_proj (reg u) V q₂ limit).prEvent_eq,prEvent_map]
    have h := missing (reg u) V q₂ limit (phase u)
    rw [add_assoc] at h
    exact h.trans le_self_add
  have he := prEvent_bind_le_add3 draw f g g (fun z => NoPairs z.1 V z.2)
    (fun z => contact z.1 V z.2) (fun _ => False) (penalty q₂ limit) check
  have zero : Pr{let _ ← draw >>= g}[False] = 0 := by simp
  rw [zero,add_zero] at he
  exact he

end DeviceBinding.SharpDate.Keyed.Sample.Recorded
