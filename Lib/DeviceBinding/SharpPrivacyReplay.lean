-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacySampled

/-! Supported-table invariant for the actual and simulated presentations.
No absent row is completed by invoking a fallback on a released packet.
The keyed check succeeds for every total extension of the stored cells.
The simulated marker is a stopped presentation with the prior intact. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session
open Honest (Trial Table)
open Honest.Online (Plan Registration)

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)
    (x : BLSScalar) (start : Table)

/-- A release changes at most the three named rows. Every prior reply,
including a reply reused for verification, is retained literally. -/
def Rows (y : Honest.Result) : Prop :=
  Honest.Preserves start y.2 ∧
    (y = (none,start) ∨ ∃ o, y.1 = some o ∧
      (∀ i, ∃ a, y.2 (Honest.readQueries p d n hash o i) = some a) ∧
      (∀ j, (∀ i, j ≠ Honest.readQueries p d n hash o i) → y.2 j = start j) ∧
      ∀ H, Honest.Extends y.2 H → verify p d n hash H x o = true)

theorem no_read : Rows p d n hash x start (none,start) :=
  ⟨fun _ _ h => h,.inl rfl⟩

variable [DecidableEq Address]

theorem real_rows (ok : Honest.Ready p d w x) {y : Honest.Result}
    (h : y ∈ support (Honest.threeRead p d n hash cyclic w start)) :
    Rows p d n hash x start y := by
  rw [Honest.threeRead,mem_support_bind_iff] at h
  obtain ⟨r,_,hz⟩ := h
  obtain ⟨old,free,act⟩ := Honest.read_support p d n hash cyclic w r start hz
  refine ⟨old,?_⟩
  split at act
  next pass =>
    obtain ⟨o,ho,stored,checked⟩ :=
      (Honest.succeeds_iff p d n hash cyclic w x r start ok hz).mpr pass
    refine .inr ⟨o,ho,stored,?_,checked⟩
    have eq := Option.some.inj (ho.symm.trans (act.2 _ (Honest.total_extends y.2)))
    intro j away
    rw [eq,Honest.replay] at away
    exact free j (away 0) (away 1) (away 2)
  next => exact .inl act

local notation "Bad" => collision p d n hash start

/-- An uncensored simulator release comes from the actual wallet
support, even for an arbitrary occupied initial cache. -/
theorem after_origin (ok : Honest.Ready p d w x) {z : Observation}
    (h : z ∈ support (afterPrior p d n hash cyclic start)) :
    z ∈ support (withFront p d n hash cyclic w start) ∨
      marker z ∧ z.2 = (none,start) := by
  by_cases hit : Bad z
  · right
    rw [afterPrior,support_map] at h
    obtain ⟨t,_,rfl⟩ := h
    change Bad (suppress p d n hash start (restore start t)) at hit
    change marker (suppress p d n hash start (restore start t)) ∧ _
    by_cases h₀ : Bad (restore start t)
    · exact ⟨(marker_sim p d n hash start _).mpr h₀,by
        rw [Function.comp_apply,suppress,ite_eq_left h₀]⟩
    · rw [suppress,ite_eq_right h₀] at hit
      exact (h₀ hit).elim
  · left
    have eq := prior_law p d n hash cyclic w start ok.issued ok.lower ok.upper
    have mem : some z ∈ support (censor Bad <$> afterPrior p d n hash cyclic start) := by
      rw [support_map]
      exact ⟨z,h,ite_eq_right hit⟩
    rw [← support_eq_of_evalDistEq eq,support_map] at mem
    obtain ⟨v,hv,showed⟩ := mem
    unfold censor at showed
    split at showed
    · cases showed
    · exact Option.some.inj showed ▸ hv

theorem simulator_rows (ok : Honest.Ready p d w x) {u : Full}
    (h : u ∈ support (priorFull p d n hash cyclic start)) :
    Rows p d n hash x start u.1.2 ∧ u = scored p d n hash x u.1 := by
  rw [priorFull,support_map] at h
  obtain ⟨z,hz,rfl⟩ := h
  rcases after_origin p d n hash cyclic w x start ok hz with actual | ⟨_,abort⟩
  · have mem : z.2 ∈ support (Prod.snd <$> withFront p d n hash cyclic w start) := by
      rw [support_map]
      exact ⟨z,actual,rfl⟩
    rw [forget] at mem
    exact ⟨real_rows p d n hash cyclic w x start ok mem,
      (score_release p d n hash cyclic w x start ok actual).symm⟩
  · change Rows p d n hash x start z.2 ∧ reported z = scored p d n hash x z
    rw [abort]
    refine ⟨no_read _ _ _ _ _ _,?_⟩
    simp only [reported,scored,abort,Option.map_none]

/-- At the public trial boundary the keyed decision is made on exactly
the retained table. Nonce absence identifies signing refusal. -/
def Readable (y : PublicTrial) : Prop :=
  y = refusal start ∨ ∃ n r, y = project p d hash x n r ∧ Rows p d n hash x start r

theorem public_after_rows (ok : Honest.Ready p d w x) (nonce : ProbComp PluginNonce)
    {z : PublicTrial} (h : z ∈ support (publicAfter p d hash cyclic nonce start)) :
    Readable p d hash x start z := by
  rw [publicAfter,mem_support_bind_iff] at h
  obtain ⟨b,_,h⟩ := h
  unfold onCoin at h
  split at h
  · rw [support_pure,Set.mem_singleton_iff] at h
    exact .inl h
  · simp only [joined,mem_support_bind_iff,support_map] at h
    obtain ⟨a,_,y,hy,rfl⟩ := h
    obtain ⟨rows,score⟩ := simulator_rows p d a hash cyclic w x start ok hy
    refine .inr ⟨a,y.1.2,?_,rows⟩
    exact congrArg (released a) score

theorem trial_rows {Raw : Type} (policy : Honest.Policy Raw)
    (m : Raw) (pk : BlsG1) (h v : BLSScalar) (nonce : ProbComp PluginNonce)
    (setup : Honest.Setup p x) (ok : Honest.Admissible p d policy m pk h v)
    {t : Trial Raw}
    (ht : t ∈ support (Honest.trial p d hash cyclic x policy m pk h nonce start)) :
    Readable p d hash x start (view p d hash x t) := by
  rw [Honest.trial,mem_support_bind_iff] at ht
  obtain ⟨e,_,ht⟩ := ht
  cases hs : Honest.issue p x policy m pk e with
  | none =>
    simp only [hs,support_pure,Set.mem_singleton_iff] at ht
    subst t
    exact .inl rfl
  | some a =>
    simp only [hs,Honest.afterIssue,mem_support_bind_iff,support_map] at ht
    obtain ⟨b,_,r,hr,rfl⟩ := ht
    have ready := (Honest.ready_of_issue p d x policy m pk h v setup ok e hs).2
    exact .inr ⟨b,r,congrFun (view_recorded p d hash x a b) r,
      real_rows p d b hash cyclic _ x start ready hr⟩

namespace Sampled

/-- At each installed key in the covered part of the theorem, real and
simulated observations obey the same table and verifier invariant. No
bound on the number of earlier replies is needed for this property. -/
theorem key_replay {Raw : Type} (s : Scope) (R : Registration Raw) (i : Inputs Raw)
    (k : BLSScalarˣ) (ok : good s R i (R.parameters k)) {z : Published}
    (hz : z ∈ support (realAt s R i k) ∨
      z ∈ support (simulateAt s R (R.parameters k).issuer)) :
    let params := R.parameters k
    z = publish s params z.outcome ∧
      Readable params (s.range params) s.hash k (s.prior params) z.outcome := by
  let params := R.parameters k
  obtain ⟨v,hv⟩ := ok
  have setup := R.setup k
  rcases hz with real | sim
  · rw [realAt,support_map] at real
    obtain ⟨t,ht,rfl⟩ := real
    exact ⟨rfl,trial_rows params (s.range params) s.hash R.cyclic k (s.prior params)
      (R.policy params) (i.raw params) (i.point params) (i.holder params) v
      (s.nonce params) setup hv ht⟩
  · rw [simulateAt,support_map] at sim
    obtain ⟨y,hy,rfl⟩ := sim
    have nz : Honest.issue params k (R.policy params) (i.raw params)
        (i.point params) 0 ≠ none := by
      rw [ne_eq,refusal_iff params (s.range params) k (R.policy params) (i.raw params)
        (i.point params) (i.holder params) v setup hv,add_zero]
      exact k.ne_zero
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp nz
    have ready := (Honest.ready_of_issue params (s.range params) k (R.policy params)
      (i.raw params) (i.point params) (i.holder params) v setup hv 0 ha).2
    exact ⟨rfl,public_after_rows params (s.range params) s.hash R.cyclic _
      k (s.prior params) ready (s.nonce params) hy⟩

end Sampled

end DeviceBinding.SharpDate.Privacy
