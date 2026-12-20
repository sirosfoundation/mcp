-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPriorSampleRate

/-! On ordinary sampled issuer views an actual packet is equivalent
to reaching an accepted presentation. This includes arbitrary prior
tables and both kinds of stop, before signing success or at the wallet. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw) (i j : Inputs Raw)
    (ok : Eligibility.AdmittedWhenSignable R i j s) (side : Bool)

include ok

theorem sampled_passed {z} (hz : z ∈ support (sampled s R i j side)) :
    ReachedWith Passed z ↔ ∃ n v, z.2 = some (n,v) ∧ v.1.2.1 ≠ none := by
  rw [sampled_law,mem_support_bind_iff] at hz
  obtain ⟨k,_,hk⟩ := hz
  let p := R.parameters k
  let l := holderAt i p
  let t := holderAt j p
  let d := s.range p
  let policy := R.policy p
  have cyc : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1) := R.cyclic
  change z ∈ support (real p d s.hash cyc k policy l t (s.nonce p) (s.prior p) side) at hk
  rw [real_law,mem_support_bind_iff] at hk
  obtain ⟨e,_,he⟩ := hk
  rw [mem_support_bind_iff] at he
  obtain ⟨f,_,out⟩ := he
  by_cases stop : issue p k policy l.raw l.point e = none ∨
      issue p k policy t.raw t.point f = none
  · rw [refusal p d s.hash cyc k policy l t (s.nonce p) (s.prior p) side e f stop,
      support_pure,Set.mem_singleton_iff] at out
    rw [out]
    simp [ReachedWith]
  have can : Eligibility.BothSignable R i j p := by
    by_contra fail
    exact stop (Eligibility.forced p R i j k fail e f)
  obtain ⟨left,right⟩ := ok p (R.installed k) can
  obtain ⟨le,ri⟩ := not_or.mp stop
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp le
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp ri
  obtain ⟨_,ui,wi⟩ := row_ready p d k policy (R.setup k) l left e ha
  obtain ⟨_,uj,wj⟩ := row_ready p d k policy (R.setup k) t right f hb
  have ready : Ready p d (choose (signedRow l a) (signedRow t b) side) k := by
    cases side
    · exact wi
    · exact wj
  rw [both p d s.hash cyc k policy l t (s.nonce p) (s.prior p) side e f a b ha hb ui uj,
    mem_support_bind_iff] at out
  obtain ⟨n,_,ho⟩ := out
  rw [support_map] at ho
  obtain ⟨v,hv,rfl⟩ := ho
  rw [Privacy.observed,support_map] at hv
  obtain ⟨y,hy,rfl⟩ := hv
  rw [Privacy.score_release p d n s.hash cyc _ k (s.prior p) ready hy]
  constructor
  · intro pass
    have yes : Passed (Privacy.reported y) := pass.2
    exact ⟨n,Privacy.reported y,rfl,yes.1⟩
  · rintro ⟨_,v,eq,present⟩
    have hv : Privacy.reported y = v := congrArg Prod.snd (Option.some.inj eq)
    subst v
    change y.2.1 ≠ none at present
    obtain ⟨o,ho⟩ := Option.ne_none_iff_exists'.mp present
    simp [ReachedWith,evidence,ledger_log,ha,hb,Passed,Privacy.reported,ho]

theorem fresh_passed {z} (hz : z ∈ support (sampled s R i j side)) :
    FreshView s.hash z → ReachedWith Passed z := by
  intro fresh
  apply (sampled_passed s R i j ok side hz).mpr
  unfold FreshView at fresh
  cases h : z.2 with
  | none => simp [h] at fresh
  | some y =>
    obtain ⟨n,v⟩ := y
    rw [h] at fresh
    obtain ⟨o,ho,_⟩ := fresh
    exact ⟨n,v,rfl,by rw [ho]; exact Option.some_ne_none _⟩

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
