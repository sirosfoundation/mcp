-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeRead
import DeviceBinding.SharpBridgeReleased

/-! A released packet has a supporting signed input in the retained
successful log. This is a property of the original alone, including
when replay does not return the sibling proofs. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Honest.Online Privacy.Sampled OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {Raw H I : Type}

def backed (r : Profile.Rules) (z : Original H Raw) : Prop :=
  let R := z.2.1
  let k := z.2.2.1
  let p := R.parameters k
  ∀ o, z.2.2.2.result.1 = some o →
    Keyed.Supported p (r.range p) k (R.policy p) z.2.2.2.log o

variable [DecidableEq Address]

private theorem at_issuer (R : Registration Raw) (P : Plan Raw) (k : BLSScalarˣ)
    (ok : R.Covered P (R.parameters k)) {y}
    (hy : y ∈ support (challenge (R.parameters k) k (R.policy (R.parameters k))
        (R.cappedHolder P))) :
    let p := R.parameters k
    Keyed.Live.Backed p (P.range p) k (R.policy p) (attachReplay y) := by
  let p := R.parameters k
  let l := R.policy p
  let M := Honest.monitored p (P.range p) P.hash R.cyclic k l (P.raw p) (P.point p)
    (P.holder p) (P.nonce p) (P.prior p)
  have law := (capped_original R P k ok).trans
    (Honest.monitored_original p (P.range p) P.hash R.cyclic k l (P.raw p) (P.point p)
      (P.holder p) (P.nonce p) (P.prior p)).symm
  have hs : (attachReplay y).1 ∈ support (Prod.fst <$> M) := by
    rw [← support_eq_of_evalDistEq law,support_map]
    exact ⟨y,hy,rfl⟩
  rw [support_map] at hs
  obtain ⟨t,ht,eq⟩ := hs
  obtain ⟨v,hv⟩ := ok
  have row := (Keyed.Live.monitored_accounted p (P.range p) P.hash R.cyclic k l
    (P.raw p) (P.point p) (P.holder p) (P.nonce p) (P.prior p) v (R.setup k) hv ht).row
  dsimp only
  unfold Keyed.Live.Backed
  rw [← eq]
  exact row

theorem mapped_backed (draw : ProbComp I) (reg : I → Registration Raw)
    (read : Parameters → ProbComp (H × Honest.Table)) (r : Profile.Rules) (i : Inputs Raw)
    (ok : Profile.admitted reg (Profile.Prefix.scope r (fun _ => none)) i)
    {z} (hz : z ∈ support (strip <$> Profile.AfterKey.runs draw reg read r i)) :
    backed r z := by
  rw [support_map] at hz
  obtain ⟨run,hz,rfl⟩ := hz
  rw [Profile.AfterKey.runs,Profile.AfterKey.after,mem_support_bind_iff] at hz
  obtain ⟨u,_,hk⟩ := hz
  dsimp only at hk
  rw [mem_support_bind_iff] at hk
  obtain ⟨k,_,ha⟩ := hk
  rw [mem_support_bind_iff] at ha
  obtain ⟨a,_,h⟩ := ha
  rw [support_map] at h
  obtain ⟨y,hy,rfl⟩ := h
  exact at_issuer (reg u) (plan (Profile.Prefix.scope r a.2) i) k (ok u _ ((reg u).installed k)) hy

theorem inspect_released (r : Profile.Rules) (x : InputTrace Raw)
    (reply : x.2.1.1.2.isSome)
    (accepted : let p := x.1.parameters x.2.2.1
                Replay.Accepted p (r.range p) (Replay.nonce32 x.2.2.2.2.1)
                  r.hash x.2.2.1 x.2.2.2.2.2) :
    (inspect r x).2.2.2.result.1 = some x.2.2.2.2.2.1 := by
  let p := x.1.parameters x.2.2.1
  have guard : live x.2.2.2.2.2.1 :=
    (Bool.and_eq_true_iff.mp ((Replay.decision p (r.range p) (Replay.nonce32 x.2.2.2.2.1)
      r.hash x.2.2.1 x.2.2.2.2.2).mp accepted).1).1
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp reply
  simp only [inspect,shown,hs,Honest.Online.attach,decode,guard,ite_true,Honest.restore]

end DeviceBinding.SharpDate.Bridge
