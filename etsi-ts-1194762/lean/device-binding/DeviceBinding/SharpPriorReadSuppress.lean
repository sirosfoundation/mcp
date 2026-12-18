-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorReadMatch
import DeviceBinding.SharpPriorSuppressExact

/-! The exact suppression charge on the public lookup-list experiment.
All sampled parameters, answers and issuer fields are retained. The test
uses only the actual prior and the addresses of the released packet. -/

namespace DeviceBinding.SharpDate.Privacy.ReadList
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec

open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

open Sampled Honest.Online Keyed Keyed.Live _root_.DeviceBinding.SharpDate.Profile
open Common.Prior (suppressed suppressed_charge Touched)
variable {Raw I : Type} [DecidableEq Address] (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw) (path : Lookups.ListAt)
    (left : admitted reg (Prefix.scope r (fun _ => none)) i)
    (right : admitted reg (Prefix.scope r (fun _ => none)) j)
local notation "U" => Prefix.scope r

local notation "Reads" => Lookups.read path
local notation "Real" => AfterKey.both draw reg Reads r i j

noncomputable def suppressBoth :
    ProbComp (AfterKey.Data (Common.View Raw) Raw (List FieldWord)) :=
  AfterKey.after draw reg Reads fun R k prior =>
    let p := R.parameters k
    suppressed p (r.range p) r.hash R.cyclic k (R.policy p)
      (Common.holderAt i p) (Common.holderAt j p)
      ((U prior).nonce p) prior

noncomputable def suppressAudit : ProbComp (ReadOut Raw) :=
  (keepBoth <$> suppressBoth draw reg r i j path) >>= withAudit r.hash

def onList (rules : Rules) (z : AfterKey.Data (Common.View Raw) Raw (List FieldWord)) : Prop :=
  Touched rules.hash z.2.2.2

include left right

theorem list_charge (side : Bool) :
    Exact.Charge (onList r) (Real side) (suppressBoth draw reg r i j path) := by
  simp only [AfterKey.both,suppressBoth,AfterKey.after]
  refine Exact.Charge.bind draw _ _ fun u => ?_
  refine Exact.Charge.bind Honest.Online.keys _ _ fun k => ?_
  let R := reg u
  let p := R.parameters k
  refine Exact.Charge.bind (Reads p) _ _ fun a => ?_
  have h := suppressed_charge p (r.range p) r.hash R.cyclic k (R.policy p)
    (Common.holderAt i p) (Common.holderAt j p) ((U a.2).nonce p) a.2 (R.setup k)
    (fun _ => ⟨left u p (R.installed k),right u p (R.installed k)⟩) side
  exact h.post (fun z => (a,R,k,z)) (onList r) (fun _ => Iff.rfl)

theorem list_suppress_exact (side : Bool) :
    tv (readAudit draw reg r i j path side) (suppressAudit draw reg r i j path) =
      Pr{let z ← Real side}[onList r z] := by
  have law := readAudit_law draw reg r i j path left right side
  refine (Common.Prior.augment_law (withAudit r.hash) forgetAudit
    (withAudit_first r.hash) law _).trans ?_
  let event := fun z : Issued Raw => Touched r.hash (Common.Prior.forgetTimeout z.2.2.2)
  have he (z : AfterKey.Data (Common.View Raw) Raw (List FieldWord)) :
      event (keepBoth z) ↔ onList r z := by
    change Touched r.hash (Common.Prior.forgetTimeout (Common.Capped.embed z.2.2.2)) ↔
      Touched r.hash z.2.2.2
    rw [Common.Prior.forget_embed]
  have h := ((list_charge draw reg r i j path left right side).post keepBoth event he).exact_tv
  rw [prEvent_map,prEvent_congr _ _ _ he] at h
  exact h

end DeviceBinding.SharpDate.Privacy.ReadList
