-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeView
import DeviceBinding.SharpBridgeCapped

/-! On the support of the honest run all released packets verify against
the returned cache. Refused requests and wallet stops are retained.
The earlier read may depend on all installed public parameters. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Honest.Online Privacy.Sampled OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {Raw I H : Type}

theorem contact_release (r : Profile.Rules) (z : Original H Raw) (hit : contact r z) :
    z.2.2.2.result.1.isSome := by
  obtain ⟨_,_,_,hr,_⟩ := hit
  apply Option.isSome_iff_ne_none.mpr
  intro no
  simp [Honest.retain,no] at hr

variable [DecidableEq Address]

private theorem at_key (R : Registration Raw) (P : Plan Raw) (k : BLSScalarˣ)
    (ok : R.Covered P (R.parameters k)) {y}
    (hy : y ∈ support (challenge (R.parameters k) k (R.policy (R.parameters k))
        (R.cappedHolder P))) :
    let p := R.parameters k
    let t := (attachReplay y).1
    t.result.1.isSome ↔
      Honest.Success p (P.range p) P.hash k (R.policy p) (P.raw p) (P.point p) t := by
  let p := R.parameters k
  let d := P.range p
  let l := R.policy p
  let S := Honest.scored p d P.hash R.cyclic k l (P.raw p) (P.point p)
    (P.holder p) (P.nonce p) (P.prior p)
  have law := (capped_original R P k ok).trans
    (Honest.scored_original p d P.hash R.cyclic k l (P.raw p) (P.point p)
      (P.holder p) (P.nonce p) (P.prior p)).symm
  have hs : (attachReplay y).1 ∈ support ((fun z => z.1.1) <$> S) := by
    rw [← support_eq_of_evalDistEq law,support_map]
    exact ⟨y,hy,rfl⟩
  rw [support_map] at hs
  obtain ⟨z,hz,eq⟩ := hs
  have mon : z.1 ∈ support (Prod.fst <$> S) := by
    rw [support_map]
    exact ⟨z,hz,rfl⟩
  have reads := (Honest.monitored_reads p d P.hash R.cyclic k l (P.raw p) (P.point p)
    (P.holder p) (P.nonce p) (P.prior p) mon).2.1
  obtain ⟨v,hv⟩ := ok
  dsimp only
  rw [← eq,Option.isSome_iff_ne_none]
  exact (not_congr reads.symm).trans
    (Honest.release_success p d P.hash R.cyclic k l (P.raw p) (P.point p)
      (P.holder p) (P.nonce p) (P.prior p) v (R.setup k) hv hz)

variable (draw : ProbComp I) (reg : I → Registration Raw)
    (read : Parameters → ProbComp (H × Honest.Table)) (r : Profile.Rules) (i : Inputs Raw)
    (ok : Profile.admitted reg (Profile.Prefix.scope r (fun _ => none)) i)

local notation "W" => Profile.AfterKey.runs draw reg read r i
include ok

theorem release_iff {z} (hz : z ∈ support W) :
    (strip z).2.2.2.result.1.isSome ↔ accepts r i (strip z) := by
  rw [Profile.AfterKey.runs,Profile.AfterKey.after,mem_support_bind_iff] at hz
  obtain ⟨u,_,hk⟩ := hz
  dsimp only at hk
  rw [mem_support_bind_iff] at hk
  obtain ⟨k,_,ha⟩ := hk
  rw [mem_support_bind_iff] at ha
  obtain ⟨a,_,h⟩ := ha
  rw [support_map] at h
  obtain ⟨y,hy,rfl⟩ := h
  exact at_key (reg u) (plan (Profile.Prefix.scope r a.2) i) k (ok u _ ((reg u).installed k)) hy

theorem contact_accepts {z} (hz : z ∈ support W) :
    contact r (strip z) → accepts r i (strip z) :=
  fun hit => (release_iff draw reg read r i ok hz).mp (contact_release r _ hit)

theorem mapped_release_iff {z} (hz : z ∈ support (strip <$> W)) :
    z.2.2.2.result.1.isSome ↔ accepts r i z := by
  rw [support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact release_iff draw reg read r i ok hy

theorem mapped_contact_accepts {z} (hz : z ∈ support (strip <$> W)) :
    contact r z → accepts r i z :=
  fun hit => (mapped_release_iff draw reg read r i ok hz).mp (contact_release r _ hit)

end DeviceBinding.SharpDate.Bridge
