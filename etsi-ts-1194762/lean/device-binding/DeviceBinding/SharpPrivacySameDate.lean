-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpHonestSameDateShow
import DeviceBinding.SharpPrivacyPair

/-! Two genuine signing requests with the same DATE value and distinct
holder points. The ordering and both requests are common to the two
experiments. Only the choice of which credential to present changes.
The related generators here are a functional example. -/

namespace DeviceBinding.SharpDate.Privacy.SameDateShow
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec Honest Honest.Online
open Sampled (Scope)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- The nonce, full preparation (including digest), released packet
if any, and actual verdict if any. Issuer evidence includes the initial
table, both calls and signing coins, replies and successful log. -/
abbrev IssuerView (Raw : Type) := Common.Evidence Raw ×
    Option (PluginNonce × Front × Option Packet × Option Bool) × Honest.Table

variable {Raw : Type}

def observe (z : Common.View Raw) : IssuerView Raw :=
  match z.2 with
  | none => (z.1,none,z.1.initial)
  | some (n,u) => (z.1,some (n,u.1.1,u.1.2.1,u.2),u.1.2.2)

def unpack (y : IssuerView Raw) : Common.View Raw :=
  (y.1,y.2.1.map fun u => (u.1,(u.2.1,u.2.2.1,y.2.2),u.2.2.2))

theorem unpack_observe (z : Common.View Raw) : unpack (observe z) = z := by
  rcases z with ⟨e,(_|⟨n,u⟩)⟩ <;> rfl

theorem final_table (z : Common.View Raw) :
    (observe z).2.2 = (z.2.map fun a => a.2.1.2.2).getD z.1.initial := by
  rcases z with ⟨e,(_|⟨n,u⟩)⟩ <;> rfl

variable (b : Fixture.Basis) (s : Scope) [DecidableEq Address]
local notation "R" => PairTest.registration b
local notation "I" => PairTest.first b
local notation "J" => SameDate.other b
local notation "T" => Common.sampled s R I J
local notation "K" => Common.atKey s R I J

theorem attempts (side : Bool) {y} (hy : y ∈ support (observe <$> T side)) :
    ∃ (k : BLSScalarˣ) (e f : BLSScalar),
      y.1.params = (R).parameters k ∧ y.1.issuer = k ∧
      y.1.calls = [((b.g,1),e),(((2 : BLSScalar) • b.g,1),f)] ∧
      (y.1.replies,y.1.log) = SameDate.result b k e f ∧
      (y.1.replies.1 = none ∨ y.1.replies.2 = none →
        y.2.1 = none ∧ y.2.2 = y.1.initial) := by
  rw [support_map] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨k,e,f,params,key,calls,rows,stop⟩ := SameDate.two_attempts b s side hz
  have issuer : (observe z).1 = z.1 := by cases h : z.2 <;> simp [observe,h]
  rw [issuer]
  refine ⟨k,e,f,params,key,calls,rows,?_⟩
  intro refused
  rw [observe,stop refused]
  exact ⟨rfl,rfl⟩

variable (hs : ∀ p, s.range p = Fixture.request)
include hs

theorem fixed (k : BLSScalarˣ) :
    observe <$> K false k =ᵈ observe <$> K true k := by
  let p := (R).parameters k
  obtain ⟨left,right⟩ := SameDate.admitted b s hs p ((R).installed k)
  exact (Common.real_prior p (s.range p) s.hash (R).cyclic k ((R).policy p)
    (Common.holderAt I p) (Common.holderAt J p) (s.nonce p) (s.prior p)
    ((R).setup k) left right).map observe

theorem sampled : observe <$> T false =ᵈ observe <$> T true :=
  (Common.sampled_privacy s R I J (SameDate.admitted b s hs)).map observe

omit hs in
theorem empty (hash : Digest) (nonce : Parameters → ProbComp PluginNonce) :
    let a := PairTest.common hash nonce (fun _ _ => none)
    (observe <$> Common.sampled a R I J false =ᵈ observe <$> Common.sampled a R I J true) ∧
    ∀ k, observe <$> Common.atKey a R I J false k =ᵈ observe <$> Common.atKey a R I J true k :=
  ⟨sampled b _ (fun _ => rfl), fixed b _ (fun _ => rfl)⟩

end DeviceBinding.SharpDate.Privacy.SameDateShow
