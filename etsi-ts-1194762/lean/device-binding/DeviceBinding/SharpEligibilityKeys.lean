-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCommonTwoRequests

/-! A public condition for whether a raw request has any signing support.
The issuer still draws its actual exponent on each call. Even a stopped
trial keeps both calls and any successful response in the other position. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Eligibility
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} (p : Parameters) (policy : Policy Raw) (h : Holder Raw)

def CanSign : Prop :=
  ∃ u, request policy h.raw h.point = some u ∧ signedPoint p u ≠ 0

theorem canSign_iff :
    CanSign p policy h ↔ policy.admits h.raw h.point = true ∧ h.point ≠ 0 ∧
      ∃ v, policy.encode h.raw = some v ∧ signedPoint p (h.point,v) ≠ 0 := by
  constructor
  · rintro ⟨⟨point,v⟩,req,nz⟩
    obtain ⟨ok,ne,eq,enc⟩ := (request_iff _ _ _ _).mp req
    change point = h.point at eq
    subst point
    exact ⟨ok,ne,v,enc,nz⟩
  · rintro ⟨ok,ne,v,enc,nz⟩
    exact ⟨(h.point,v),(request_iff _ _ _ _).mpr ⟨ok,ne,rfl,enc⟩,nz⟩

theorem issue_success (x e : BLSScalar) :
    issue p x policy h.raw h.point e ≠ none ↔ CanSign p policy h ∧ x + e ≠ 0 := by
  unfold issue CanSign
  cases eq : request policy h.raw h.point with
  | none => simp
  | some u =>
    by_cases zero : x + e = 0 ∨ signedPoint p u = 0
    · simp [sign,zero]
      tauto
    · obtain ⟨d,n⟩ := not_or.mp zero
      simp [sign,d,n]

theorem signing_support (x : BLSScalar) :
    CanSign p policy h ↔ ∃ e, issue p x policy h.raw h.point e ≠ none := by
  refine ⟨fun ok => ⟨1 - x,(issue_success p policy h x _).mpr ⟨ok,?_⟩⟩,?_⟩
  · simp
  · rintro ⟨e,he⟩
    exact ((issue_success p policy h x e).mp he).1

variable (R : Registration Raw) (i j : Inputs Raw)

def BothSignable (p : Parameters) : Prop :=
  CanSign p (R.policy p) (holderAt i p) ∧ CanSign p (R.policy p) (holderAt j p)

def AdmittedWhenSignable (s : Scope) : Prop :=
  ∀ p, R.Installed p → BothSignable R i j p → good s R i p ∧ good s R j p

noncomputable def mass : ℝ≥0∞ :=
  Pr{let k ← keys}[BothSignable R i j (R.parameters k)]

theorem forced (x : BLSScalar) (no : ¬ BothSignable R i j p) (e f : BLSScalar) :
    issue p x (R.policy p) (i.raw p) (i.point p) e = none ∨
    issue p x (R.policy p) (j.raw p) (j.point p) f = none := by
  by_contra hb
  obtain ⟨a,b⟩ := not_or.mp hb
  exact no ⟨((issue_success p (R.policy p) (holderAt i p) x e).mp a).1,
    ((issue_success p (R.policy p) (holderAt j p) x f).mp b).1⟩

theorem mass_pos :
    0 < mass R i j ↔ ∃ p, R.Installed p ∧ BothSignable R i j p := by
  rw [mass,prEvent_pos_iff]
  constructor
  · rintro ⟨k,_,yes⟩
    exact ⟨R.parameters k,R.installed k,yes⟩
  · rintro ⟨p,hp,yes⟩
    obtain ⟨k,hk,rfl⟩ := (R.installed_iff p).mp hp
    exact ⟨k,hk,yes⟩

end DeviceBinding.SharpDate.Honest.Online.Common.Eligibility
