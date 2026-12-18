-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestReadList

/-! The optional signing reply and the successful log in the capped
one-call experiment at a given issuer. The projection retains refusals.
There is no assertion about equality of different post-nonce wallets. -/

namespace DeviceBinding.SharpDate.Honest.Online.ReadList
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {Raw : Type} [DecidableEq Address] (R : Registration Raw) (plan : Plan Raw)
    (k : BLSScalarˣ)

private theorem clipped (ok : R.Covered plan (R.parameters k)) :
    let q := R.parameters k
    challenge q k (R.policy q) (R.cappedHolder plan) =ᵈ
      (fun z => (clipOutput z.1,z.2)) <$> challenge q k (R.policy q) (R.replayHolder plan) := by
  let q := R.parameters k
  obtain ⟨v,hv⟩ := ok
  dsimp only
  rw [Replay.challenge_at q k (R.policy q) (R.cappedHolder plan)
        (capClient q (R.policy q) (plan.range q) plan.hash R.cyclic
          (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)) rfl,
      Replay.challenge_at q k (R.policy q) (R.replayHolder plan)
        (replayClient q (R.policy q) (plan.range q) plan.hash R.cyclic
          (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)) rfl]
  exact client_clipped q k (R.policy q) (plan.range q) plan.hash R.cyclic
    (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)
    v (R.setup k) hv

theorem at_issuer (ok : R.Covered plan (R.parameters k)) :
    let p := R.parameters k
    let l := R.policy p
    (fun z => (z.2.head?.map Entry.reply,z.2)) <$>
        challenge p k l (R.cappedHolder plan) =ᵈ (do
      let e ← $ᵗ BLSScalar
      let a := issue p k l (plan.raw p) (plan.point p) e
      pure (a.map Entry.reply,a.toList)) := by
  let p := R.parameters k
  let l := R.policy p
  refine ((clipped R plan k ok).map _).trans ?_
  rw [Functor.map_map]
  let get := fun z : Monitored Raw => (z.1.log.head?.map Entry.reply,z.1.log)
  have he := congrArg (fun z => get <$> z) (R.replay_at plan k)
  rw [Functor.map_map] at he
  change (fun u => get (attachReplay u)) <$> challenge p k l (R.replayHolder plan) =ᵈ _
  rw [he]
  simp only [Registration.monitoredAt,monitored,scored,Functor.map_map,map_bind]
  apply EvalDistEq.bind_right
  intro e
  cases hs : issue p k l (plan.raw p) (plan.point p) e with
  | none => rw [map_pure]; exact EvalDistEq.rfl
  | some a =>
    simp only [map_bind,Functor.map_map]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (plan.nonce p) _)
    apply EvalDistEq.bind_right
    intro n
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (draws (plan.range p)) _)
    apply EvalDistEq.bind_right
    intro r
    exact EvalDistEq.map_const (capture p (plan.range p) n plan.hash R.cyclic
      (credential (plan.holder p) a.input a.reply) r (plan.prior p)) (some a.reply,[a])

end DeviceBinding.SharpDate.Honest.Online.ReadList
