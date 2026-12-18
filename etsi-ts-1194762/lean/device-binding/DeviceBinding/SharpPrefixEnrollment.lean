-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrefixHistory
import DeviceBinding.SharpHonestIssuerFirst

/-! Exact common prefix through one signing attempt. A later client
is free to use its own continuation. Retain the sampled registration,
issuer, all earlier replies, optional signature, cache and successful log. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace Lookups

variable [DecidableEq Address]

variable {Raw I : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw) (path : ListAt)
local notation "Init" => Prefix.scope r (fun _ => none)
local notation "Real" => AfterKey.realView draw reg (read path) r i
local notation "Sim" => AfterKey.publicView draw reg (read path) r
local notation "Runs" => AfterKey.runs draw reg (read path) r i
local notation "Prep" => prepare path

def request (i : Inputs Raw) (p : Parameters) : Ask Raw := (i.point p,i.raw p)

def client (path : ListAt) (i : Inputs Raw) := Honest.Online.ReadList.ask path (request i)

abbrev State := Honest.Online.ReadList.St
abbrev PrefixData (Raw : Type) := Registration Raw × BLSScalarˣ × State × Table × Log Raw

def project (z : Prefix.Trial (List FieldWord) Raw) : PrefixData Raw :=
  let log := z.2.2.2.2
  (z.2.1,z.2.2.1,(z.1.1,log.head?.map Entry.reply),z.1.2,log)

local notation "C" => client path i

noncomputable def enroll : ProbComp (PrefixData Raw) :=
  Sample.Setup.joint draw reg (fun R => R.beginRun C)

omit [DecidableEq Address] in
theorem limits (p : Parameters) :
    IsQueryBoundP (C p) (· matches .inl (.inr _)) (path p).length ∧
    IsQueryBoundP (C p) (fun u => u.isRight = true) 1 ∧
    IsQueryBoundP (C p) (fun _ => True) ((path p).length+1) :=
  Honest.Online.ReadList.limits path (request i) p

theorem prefix_law (ok : admitted reg (Prefix.scope r (fun _ => none)) i) :
    project <$> Runs =ᵈ enroll draw reg i path := by
  simp only [AfterKey.runs,AfterKey.after,map_bind,Functor.map_map,enroll,Sample.Setup.joint,
    client,Honest.Online.ReadList.sampled_law]
  apply EvalDistEq.bind_right
  intro u
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  rintro ⟨answers,σ⟩
  let R := reg u
  let P := plan (Prefix.scope r σ) i
  have law := (Honest.Online.ReadList.at_issuer R P k (ok u _ (R.installed k))).map
    (fun z => (R,k,(answers,z.1),σ,z.2))
  simp only [Functor.map_map,map_bind,map_pure] at law ⊢
  exact law

end Lookups

end DeviceBinding.SharpDate.Profile
