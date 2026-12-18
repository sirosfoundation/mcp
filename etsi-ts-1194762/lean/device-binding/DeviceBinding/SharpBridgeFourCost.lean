-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeFour
import DeviceBinding.SharpBridgeCharged
import DeviceBinding.SharpHonestNoContact
import DeviceBinding.SharpHonestLiveFour
import DeviceBinding.SharpLiveContact

/-! On an accepted packet with no prior contact, the original and
three further complete executions are charged even if recovery fails.
Only replay is transported to empty, leaving the actual prior intact. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Honest Honest.Online Privacy.Sampled Keyed OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable {Raw I H : Type} [DecidableEq Address]

private theorem fresh_scored (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) (prior : Honest.Table)
    (v : BLSScalar) (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    {z} (hz : z ∈ support (scored p d hash cyclic x policy m pk h nonce prior))
    (yes : Success p d hash x policy m pk z.1.1)
    (cold : ¬ Live.Contact p d hash x prior z.1.1) : z.1.2.2 = 4 := by
  have act := (release_success p d hash cyclic x policy m pk h nonce prior v setup ok hz).mpr yes
  obtain ⟨e,⟨_,rfl⟩ | ⟨a,n,r,u,hi,_,_,hu,rfl⟩⟩ :=
    scored_support p d hash cyclic x policy m pk h nonce prior hz
  · exact (act rfl).elim
  let w := credential h a.input a.reply
  have ready := (ready_of_issue p d x policy m pk h v setup ok e hi).2
  have go : keep p w r.t r.rho = true := by
    by_contra no
    rw [capture,ite_eq_right no,support_pure,Set.mem_singleton_iff] at hu
    exact act (congrArg (fun c : Captured => c.2.1) hu)
  have noHit := mt (Live.contact_on p d hash cyclic x h prior a n r go hu).mpr cold
  have fresh : ∀ j, prior (queries p d n hash cyclic w r j) = none := by
    intro j
    by_contra hit
    exact noHit ⟨j,Option.isSome_iff_ne_none.mpr hit⟩
  rw [capture,ite_eq_left go,support_map] at hu
  obtain ⟨y,hy,rfl⟩ := hu
  rw [trial_fresh p d n hash cyclic w r prior fresh] at hy
  exact Replay.HonestRun.four p d n hash cyclic w r x (eligible p d w x r ready go) hy

private theorem fresh_issuer (R : Registration Raw) (P : Plan Raw) (k : BLSScalarˣ)
    (ok : R.Covered P (R.parameters k)) {y}
    (hy : y ∈ support (challenge (R.parameters k) k (R.policy (R.parameters k))
        (R.cappedHolder P))) :
    Live.AcceptedRun R P (k,y) → ¬ Live.Touched R P (k,y) → counter y = 4 := by
  let p := R.parameters k
  let l := R.policy p
  let d := P.range p
  obtain ⟨v,hv⟩ := ok
  have law := client_clipped p k l d P.hash R.cyclic
    (P.raw p) (P.point p) (P.holder p) (P.nonce p) (P.prior p) v (R.setup k) hv
  rw [Replay.challenge_at p k l (R.cappedHolder P)
        (capClient p l d P.hash R.cyclic
          (P.raw p) (P.point p) (P.holder p) (P.nonce p) (P.prior p)) rfl,
      support_eq_of_evalDistEq law,support_map] at hy
  obtain ⟨a,ha,rfl⟩ := hy
  have cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1) := R.cyclic
  have mon : attachReplay a ∈ support (monitored p d P.hash cyclic k l (P.raw p)
      (P.point p) (P.holder p) (P.nonce p) (P.prior p)) := by
    rw [← replay_law p k l d P.hash cyclic (P.raw p) (P.point p) (P.holder p)
      (P.nonce p) (P.prior p),support_map]
    exact ⟨a,ha,rfl⟩
  rw [monitored,support_map] at mon
  obtain ⟨t,ht,eq⟩ := mon
  change Success p d P.hash k l (P.raw p) (P.point p) (attachReplay a).1 →
    ¬ Live.Contact p d P.hash k (P.prior p) (attachReplay a).1 →
    min (attachReplay a).2.2 4 = 4
  rw [← eq]
  intro yes cold
  rw [fresh_scored p d P.hash R.cyclic k l (P.raw p) (P.point p) (P.holder p)
    (P.nonce p) (P.prior p) v (R.setup k) hv ht yes cold]
  rfl

theorem honest_four (draw : ProbComp I) (reg : I → Registration Raw)
    (read : Parameters → ProbComp (H × Honest.Table)) (r : Profile.Rules) (i : Inputs Raw)
    (ok : Profile.admitted reg (Profile.Prefix.scope r (fun _ => none)) i)
    {z} (hz : z ∈ support (Profile.AfterKey.runs draw reg read r i))
    (yes : Profile.Prefix.accepts r i z) (cold : ¬ Profile.Prefix.contact r i z) :
    z.2.2.2.1.2.2.2 = 4 := by
  rw [Profile.AfterKey.runs,Profile.AfterKey.after,mem_support_bind_iff] at hz
  obtain ⟨u,_,hk⟩ := hz
  dsimp only at hk
  rw [mem_support_bind_iff] at hk
  obtain ⟨k,_,ha⟩ := hk
  rw [mem_support_bind_iff] at ha
  obtain ⟨a,_,h⟩ := ha
  rw [support_map] at h
  obtain ⟨y,hy,rfl⟩ := h
  exact fresh_issuer (reg u) (plan (Profile.Prefix.scope r a.2) i) k
    (ok u _ ((reg u).installed k)) hy yes cold

theorem recorded_four (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt)
    (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)
    {z : ScoredTrace Raw} (hz : z ∈ support (Sample.Recorded.trials (pure ())
      (fun _ : Unit => R) (strategy R r i dummy path) 3 (some 3)))
    (yes : Profile.Prefix.accepts r i (monitor r z))
    (cold : ¬ Profile.Prefix.contact r i (monitor r z)) : z.2.2.2 = 4 := by
  have law := honest_four (pure ()) (fun _ : Unit => R) (Profile.Lookups.read path) r i ok
    (on_path R r i dummy path hz) yes cold
  have on : live z.2.2.1.2.2.2.1.1 := by
    by_contra off
    have zero := (inactive_charge R r i dummy path (some 3) hz off).2.2.2
    exact (by decide : (4 : ℕ) ≠ 0) (law.symm.trans zero)
  rw [charged R r i dummy path (some 3) hz,ite_eq_left on,law]

end DeviceBinding.SharpDate.Bridge
