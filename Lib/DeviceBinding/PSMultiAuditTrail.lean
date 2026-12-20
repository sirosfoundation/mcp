-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiPort

/-! An observer can retain every attempted request and its public reply, including policy rejections, unavailable slots and repeated disclosures. This record never contains a private table, another slot’s unreturned signature or signing randomness. -/
namespace DeviceBinding.HonestShows.Multi
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate
open Socket.Credential.MultiUser
open TripleAttribution.ByIssuer
open Pair.Service

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT : Type} [DecidableEq (Address GT)] {C : Installed} {n : ℕ} {S : Type}

abbrev Recorded (GT : Type) [DecidableEq (Address GT)] (C : Installed) (n : ℕ) (S : Type) :=
  S × (port GT C).Ask n × List ((port GT C).Ask n × (port GT C).Answer)

def observe (u : (port GT C).Step n S) :
    (port GT C).Step n (Recorded GT C n S) where
  choose z := (fun x => (x.1,x.2,x.1,z.2.2)) <$> u.choose z.1
  hear z ans := (u.hear z.1 ans,.skip,(z.2.1,ans) :: z.2.2)

def Schedule.recording (a : Schedule GT C n S) : Schedule GT C n (Recorded GT C n S) :=
  ⟨fun pk => (a.steps pk).map observe,fun pk => (a.first pk,.skip,[]),a.cap⟩

theorem append_attempt (u : (port GT C).Step n S) (z : Recorded GT C n S)
    (x) (hx : x ∈ support ((observe u).choose z)) (ans) :
    (x.1,x.2.1) ∈ support (u.choose z.1) ∧
    (observe u).hear x.2 ans = (u.hear x.2.1 ans,.skip,(x.1,ans) :: z.2.2) := by
  change x ∈ support ((fun t => (t.1,t.2,t.1,z.2.2)) <$> u.choose z.1) at hx
  rw [support_map] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨hy,rfl⟩

end DeviceBinding.HonestShows.Multi
