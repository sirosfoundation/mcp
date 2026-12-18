-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyReadCommon
import DeviceBinding.SharpPriorFill

/-! The two-request audit after public list reads. The outer
observation retains the registration, issuer, every prior reply
and the entire initial cache. Only the count and completion bit
are attached to the ordinary view. -/

namespace DeviceBinding.SharpDate.Privacy.ReadList
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Sampled Honest.Online Keyed Keyed.Live _root_.DeviceBinding.SharpDate.Profile
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw I : Type}

abbrev ReadOut (Raw : Type) := AfterKey.Data (Common.Prior.Output Raw) Raw (List FieldWord)

def forgetAudit (z : ReadOut Raw) : Issued Raw :=
  (z.1,z.2.1,z.2.2.1,z.2.2.2.1)

noncomputable def withAudit (hash : Digest) (z : Issued Raw) : ProbComp (ReadOut Raw) :=
  (fun out => (z.1,z.2.1,z.2.2.1,out)) <$> Common.Prior.append hash z.2.2.2

theorem withAudit_first (hash : Digest) (z : Issued Raw) :
    forgetAudit <$> withAudit hash z =ᵈ (pure z : ProbComp (Issued Raw)) := by
  have law := (Common.Prior.append_fst hash z.2.2.2).map
    (fun y => (z.1,z.2.1,z.2.2.1,y))
  rw [Functor.map_map,map_pure] at law
  rw [withAudit,Functor.map_map]
  exact law

/-- Exactly the simulator timeout lacks a count and bit.
The original lookup replies and both issuer attempts are unchanged. -/
theorem withAudit_support (hash : Digest) (y : Issued Raw) {z}
    (hz : z ∈ support (withAudit hash y)) :
    forgetAudit z = y ∧ (z.2.2.2.2 = none ↔ ∃ n, y.2.2.2.2 = some (n,none)) := by
  rw [withAudit,support_map] at hz
  obtain ⟨out,hout,rfl⟩ := hz
  have law := Common.Prior.append_support hash y.2.2.2 hout
  refine ⟨?_,law.2⟩
  change (y.1,y.2.1,y.2.2.1,out.1) = y
  rw [law.1]

variable [DecidableEq Address] (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw) (path : Lookups.ListAt)

local notation "U" => Prefix.scope r
local notation "Reads" => Lookups.read path

noncomputable def readAudit (side : Bool) : ProbComp (ReadOut Raw) :=
  AfterKey.after draw reg Reads fun R k prior =>
    let p := R.parameters k
    Common.Prior.record <$> Common.Prior.auditReal p (r.range p) r.hash R.cyclic k
      (R.policy p) (Common.holderAt i p) (Common.holderAt j p)
      ((U prior).nonce p) prior side

variable (left : admitted reg (Prefix.scope r (fun _ => none)) i)
    (right : admitted reg (Prefix.scope r (fun _ => none)) j)
include left right

theorem readAudit_law (side : Bool) :
    readAudit draw reg r i j path side =ᵈ
      ((keepBoth <$> AfterKey.both draw reg Reads r i j side) >>= withAudit r.hash) := by
  simp only [readAudit,AfterKey.both,AfterKey.after,map_bind,bind_assoc]
  refine EvalDistEq.bind_right _ fun u => ?_
  refine EvalDistEq.bind_right _ fun k => ?_
  refine EvalDistEq.bind_right _ fun a => ?_
  let R := reg u
  let p := R.parameters k
  have law := (Common.Prior.fill_law p (r.range p) r.hash R.cyclic k (R.policy p)
    (Common.holderAt i p) (Common.holderAt j p) ((U a.2).nonce p) a.2 side (R.setup k)
    (left u p (R.installed k)) (right u p (R.installed k))).map
    (fun y => (a,R,k,y))
  simp only [map_bind,bind_map_left,Functor.map_map] at law ⊢
  exact law

theorem readAudit_eq :
    readAudit draw reg r i j path false =ᵈ readAudit draw reg r i j path true := by
  have first := readAudit_law draw reg r i j path left right false
  have second := readAudit_law draw reg r i j path left right true
  have equal := (AfterKey.issuer_equal draw reg Reads r i j left right).map keepBoth
  exact first.trans ((equal.bind_left (withAudit r.hash)).trans second.symm)

end DeviceBinding.SharpDate.Privacy.ReadList
