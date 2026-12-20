-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileAfterKey

/-! The holder receives the actual prior cache. Both comparisons keep
the entire lookup result including its old replies. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace AfterKey

variable {Raw I H T : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (read : Parameters → ProbComp (H × Table)) (coins : ProbComp T)
    (prepare : T → Parameters → H × Table)

    (r : Rules) (i j : Inputs Raw) [DecidableEq Address]
noncomputable def scope (r : Rules) (prepare : T → Parameters → H × Table) (t : T) : Scope :=
  context r (fun p => (prepare t p).2)

local notation "S" => scope r prepare
local notation "U" => Prefix.scope r

noncomputable def runs : ProbComp (Prefix.Trial H Raw) :=
  after draw reg read (fun R k cache =>
    challenge (R.parameters k) k (R.policy (R.parameters k))
      (R.cappedHolder (plan (U cache) i)))

noncomputable def showRun (z : Prefix.Trial H Raw) := (z.1,observe (U z.1.2) z.2)

noncomputable def realView := showRun r <$> runs draw reg read r i
noncomputable def publicView :=
  after draw reg read (fun R k cache =>
    coinSimAt (U cache) R (R.parameters k).issuer)

variable (law : ∀ p, read p =ᵈ (fun t => prepare t p) <$> coins)
include law

theorem run_law :
    runs draw reg read r i =ᵈ (coins >>= fun t =>
      retain prepare t <$> Capped.play draw reg (S t) i) := by
  refine (order draw reg read coins prepare law _).trans ?_
  apply EvalDistEq.bind_right
  intro t
  apply EvalDistEq.map
  unfold Capped.play Sample.Setup.joint
  apply EvalDistEq.bind_right
  intro u
  apply EvalDistEq.map
  apply EvalDistEq.bind_right
  intro k
  let R := reg u
  let p := R.parameters k
  dsimp only
  rw [Replay.challenge_at p k (R.policy p)
    (R.cappedHolder (plan (U (prepare t p).2) i)) (R.cappedHolder (plan (S t) i)) rfl]

theorem sim_law :
    publicView draw reg read r =ᵈ (coins >>= fun t =>
      retain prepare t <$> simulator draw reg (S t)) := by
  exact order draw reg read coins prepare law
    (fun R k cache => coinSimAt (U cache) R (R.parameters k).issuer)

variable (ok : admitted reg (Prefix.scope r (fun _ => none)) i)
include ok

theorem real_law :
    realView draw reg read r i =ᵈ (coins >>= fun t =>
      retain prepare t <$> viewLaw draw reg (S t) i) := by
  refine ((run_law draw reg read coins prepare r i law).map (showRun r)).trans ?_
  rw [map_bind]
  apply EvalDistEq.bind_right
  intro t
  have eq := (Capped.observed draw reg (S t) i ok).map (retain prepare t)
  rw [Functor.map_map] at eq ⊢
  exact eq

theorem same (other : admitted reg (Prefix.scope r (fun _ => none)) j) :
    realView draw reg read r i =ᵈ realView draw reg read r j := by
  refine (real_law draw reg read coins prepare r i law ok).trans
    (EvalDistEq.trans ?_ (real_law draw reg read coins prepare r j law other).symm)
  apply EvalDistEq.bind_right
  intro t
  exact (Profile.two draw reg (S t) i j ok other).map (retain prepare t)

end AfterKey

end DeviceBinding.SharpDate.Profile
