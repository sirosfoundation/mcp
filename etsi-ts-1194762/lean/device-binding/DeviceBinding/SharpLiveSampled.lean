-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveReport

/-! A sampled issuer, one live signing query and capture only on actual
release. This honest client requires no dummy packet. Its three-query
replay agrees with the uncapped replay on the wallet on every release.
The statement has no adversarial signing bound as a premise. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest OracleComp OracleSpec ENNReal
open Honest.Online
variable {Raw : Type} (R : Registration Raw) (plan : Plan Raw)

abbrev Run (Raw : Type) := BLSScalarˣ × ReplayOutput × Log Raw

def AcceptedRun (z : Run Raw) : Prop :=
  let p := R.parameters z.1
  Success p (plan.range p) plan.hash z.1 (R.policy p) (plan.raw p)
    (plan.point p) (attachReplay z.2).1

def ReturnedRun (z : Run Raw) : Prop :=
  let p := R.parameters z.1
  Matches p (plan.range p) plan.hash z.1 (R.policy p) (plan.holder p) (attachReplay z.2)

variable [DecidableEq Address] (ε : ℝ≥0∞)
local notation "T" => R.sampled (R.replayHolder plan)
local notation "Y" => AcceptedRun R plan
local notation "G" => ReturnedRun R plan

def UniformPrice : Prop :=
  ∀ k : BLSScalarˣ, let p := R.parameters k
    PairPrice p (plan.range p) plan.hash R.cyclic k (plan.prior p) ε

theorem uniform_empty (empty : ∀ p, R.Installed p → plan.prior p = fun _ => none) :
    UniformPrice R plan (9 * Replay.scalarFee) := by
  intro k
  dsimp only
  rw [empty _ (R.installed k)]
  exact empty_price _ _ _ _ _

theorem sampled_price (coverage : ∀ p, R.Installed p → R.Covered plan p)
    (bound : UniformPrice R plan ε) :
    Pr{let z ← T}[Y z ∧ ¬ G z] ≤ Pr{let z ← T}[Y z] * ε := by
  unfold Registration.sampled
  apply price_bind
  intro k
  rw [prEvent_map,prEvent_map]
  let p := R.parameters k
  obtain ⟨v,hv⟩ := coverage _ (R.installed k)
  exact online_price p (plan.range p) plan.hash R.cyclic k (R.policy p)
    (plan.raw p) (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p)
    ε v (R.setup k) hv (bound k)

/-- Full pre-replay law, one issuer call, exact honest acceptance and
unconditional failure to both accept and recover the same credential. -/
theorem availability (coverage : ∀ p, R.Installed p → R.Covered plan p)
    (bound : UniformPrice R plan ε) :
    ((fun z => (z.1,(attachReplay z.2).1)) <$> T =ᵈ
      (fun z => (z.1,attach z.2)) <$> R.sampled (R.holderClient plan)) ∧
    (∀ p, IsQueryBoundP (R.replayHolder plan p) (fun u => u.isRight = true) 1) ∧
    Pr{let z ← T}[Y z] = (1 - Honest.fee)^3 ∧
    Pr{let z ← T}[Y z ∧ ¬ G z] ≤ (1 - Honest.fee)^3 * ε ∧
    Pr{let z ← T}[¬ (Y z ∧ G z)] ≤
      (1 - (1 - Honest.fee)^3) + (1 - Honest.fee)^3 * ε := by
  have yes : Pr{let z ← T}[Y z] = (1 - Honest.fee)^3 :=
    R.sampled_replay_exact plan coverage
  have miss := sampled_price R plan ε coverage bound
  rw [yes] at miss
  refine ⟨R.sampled_replay_original plan,R.replay_calls plan,yes,miss,?_⟩
  have or := prEvent_or_le T (fun z => ¬ Y z) (fun z => Y z ∧ ¬ G z)
  rw [prEvent_not_eq_one_sub,yes] at or
  refine (prEvent_mono _ _ _ ?_).trans (or.trans (add_le_add le_rfl miss))
  intro z no
  by_cases good : Y z
  · exact .inr ⟨good,fun got => no ⟨good,got⟩⟩
  · exact .inl good

end DeviceBinding.SharpDate.Keyed.Live
