-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestReplayClient
import DeviceBinding.SharpHonestPrepaid

/-! A single public client chosen before drawing the issuer exponent.
Its request, holder point, scalar, prior cache and nonce sampler are
selected from the installed public context. The experiment retains the
key for scoring, the successful log and the original wallet cache. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal

namespace Registration

variable {Raw : Type} (R : Registration Raw) (plan : Plan Raw)
    [DecidableEq Address]

noncomputable def replayHolder (params : Parameters) :
    OracleComp (SignerSpec Raw) ReplayOutput :=
  let p := R.forIssuer params.issuer
  replayClient p (R.policy p) (plan.range p) plan.hash R.cyclic (plan.raw p)
    (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p) p

theorem replay_calls (params : Parameters) :
    IsQueryBoundP (R.replayHolder plan params) (fun t => t.isRight = true) 1 :=
  replay_budget (R.forIssuer params.issuer) _ _ _ R.cyclic _ _ _ _ _

noncomputable def monitoredAt (key : BLSScalarˣ) : ProbComp (Monitored Raw) :=
  let p := R.parameters key
  monitored p (plan.range p) plan.hash R.cyclic key (R.policy p) (plan.raw p)
    (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p)

theorem replay_at (key : BLSScalarˣ) :
    let p := R.parameters key
    attachReplay <$> challenge p key (R.policy p) (R.replayHolder plan) =
      R.monitoredAt plan key := by
  let p := R.parameters key
  exact replay_law p key (R.policy p) (plan.range p) plan.hash R.cyclic (plan.raw p)
    (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p)

theorem sampled_replay :
    (fun z => (z.1,attachReplay z.2)) <$> R.sampled (R.replayHolder plan) =
      (do
        let key ← keys
        Prod.mk key <$> R.monitoredAt plan key) := by
  simp only [sampled,map_bind]
  refine bind_congr fun key => ?_
  rw [← R.replay_at plan key,Functor.map_map,Functor.map_map]

theorem prepaid_replay :
    (fun z => (z.1,attachReplay z.2)) <$> R.prepaid 1 (R.replayHolder plan) =ᵈ
      (do
        let key ← keys
        Prod.mk key <$> R.monitoredAt plan key) := by
  rw [← R.sampled_replay plan]
  exact (R.prepaid_law 1 _ (fun p _ => R.replay_calls plan p)).map _

/-- After erasing replay, even the joint law of key, log, nonce, packet,
and full wallet cache is the law of the uninstrumented online client. -/
theorem sampled_replay_original :
    (fun z => (z.1,(attachReplay z.2).1)) <$> R.sampled (R.replayHolder plan) =ᵈ
    (fun z => (z.1,attach z.2)) <$> R.sampled (R.holderClient plan) := by
  rw [R.sampled_law]
  have lift := congrArg (fun z => (fun t => (t.1,t.2.1)) <$> z) (R.sampled_replay plan)
  rw [Functor.map_map,map_bind] at lift
  rw [lift]
  refine EvalDistEq.bind EvalDistEq.rfl fun key => ?_
  let p := R.parameters key
  have law := monitored_original p (plan.range p) plan.hash R.cyclic key (R.policy p)
    (plan.raw p) (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p)
  have both := law.map (Prod.mk key)
  rw [Functor.map_map] at both ⊢
  exact both

theorem sampled_replay_reads {z}
    (hz : z ∈ support (R.sampled (R.replayHolder plan))) :
    let p := R.parameters z.1
    let u := attachReplay z.2
    readRecorded p (plan.range p) plan.hash u.1 = u.2.1.map Prod.fst ∧
    (u.2.1 = none ↔ u.1.result.1 = none) ∧
    (u.2.1 = none → u.1.result.2 = plan.prior p ∧ u.2.2 = 0) := by
  rw [sampled,mem_support_bind_iff] at hz
  obtain ⟨key,_,step⟩ := hz
  rw [support_map] at step
  obtain ⟨y,hy,rfl⟩ := step
  let p := R.parameters key
  exact replay_reads p key (R.policy p) (plan.range p) plan.hash R.cyclic
    (plan.raw p) (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p) hy

theorem sampled_replay_exact (coverage : ∀ p, R.Installed p → R.Covered plan p) :
    Pr{let z ← R.sampled (R.replayHolder plan)}[
      let p := R.parameters z.1
      Success p (plan.range p) plan.hash z.1 (R.policy p) (plan.raw p)
        (plan.point p) (attachReplay z.2).1] = (1 - fee) ^ 3 := by
  have law := (R.sampled_replay_original plan).prEvent_eq (fun z =>
    let p := R.parameters z.1
    Success p (plan.range p) plan.hash z.1 (R.policy p) (plan.raw p) (plan.point p) z.2)
  rw [prEvent_map,prEvent_map] at law
  exact law.trans (R.sampled_exact plan coverage)

end Registration


end DeviceBinding.SharpDate.Honest.Online
