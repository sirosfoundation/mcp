-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.SharpVecCommonClient
import DeviceBinding.SharpVecTrialPrivacy

/-! Privacy of the choice of one presentation after two actual signing
calls. The issuer knows both requests, signing coins, replies, successful
log entries and the common prior cache. Both attempts remain visible
even when a refusal prevents any presentation. -/

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Raw : Type} (p : Config L N D) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) (policy : Policy L Raw) (i j : Holder L Raw)
    (nonce : ProbComp PluginNonce) (initial : Table L N D)
    [DecidableEq (Address L N D)]

def Matched : Prop := Privacy.Single.seen p policy i.raw = Privacy.Single.seen p policy j.raw

local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "K" => onCoins p hash cyclic x policy i j nonce initial

omit [DecidableEq (Address L N D)] in
theorem eligible (side : Bool) (setup : Setup p x)
    (left : Cleared p policy i) (right : Cleared p policy j) (same : Matched p policy i j)
    (e f : BLSScalar) {a b : Entry L Raw} (hi : I e = some a) (hj : J f = some b) :
    let w := choose (signedRow i a) (signedRow j b) side
    Ready p w x ∧ Privacy.revealed p w = Privacy.Single.seen p policy i.raw := by
  obtain ⟨ea,ra⟩ := ready_of_issue p x policy i.raw i.point i.scalar setup left e hi
  obtain ⟨eb,rb⟩ := ready_of_issue p x policy j.raw j.point j.scalar setup right f hj
  cases side
  · refine ⟨ra,?_⟩
    change a.input.2 ∘ p.layout.rev = _
    rw [ea]
    rfl
  · refine ⟨rb,?_⟩
    change b.input.2 ∘ p.layout.rev = _
    rw [eb]
    exact Eq.symm same

theorem coin_equal (e f : BLSScalar) (setup : Setup p x)
    (left : Cleared p policy i) (right : Cleared p policy j) (same : Matched p policy i j) :
    K false e f =ᵈ K true e f := by
  by_cases miss : I e = none ∨ J f = none
  · rw [refusal p hash cyclic x policy i j nonce initial false e f miss,
        refusal p hash cyclic x policy i j nonce initial true e f miss]
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (not_or.mp miss).1
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (not_or.mp miss).2
  have ui := (row_ready p x policy setup i left e ha).2.1
  have uj := (row_ready p x policy setup j right f hb).2.1
  obtain ⟨ri,ei⟩ := eligible p x policy i j false setup left right same e f ha hb
  obtain ⟨rj,ej⟩ := eligible p x policy i j true setup left right same e f ha hb
  rw [both p hash cyclic x policy i j nonce initial false e f a b ha hb ui uj,
      both p hash cyclic x policy i j nonce initial true e f a b ha hb ui uj]
  exact EvalDistEq.bind_right _ fun n =>
    (Privacy.full_two p n hash cyclic initial _ x _ ri rj (ei.trans ej.symm)).map _

theorem real_equal (setup : Setup p x)
    (left : Cleared p policy i) (right : Cleared p policy j) (same : Matched p policy i j) :
    real p hash cyclic x policy i j nonce initial false =ᵈ
      real p hash cyclic x policy i j nonce initial true := by
  rw [real_law,real_law]
  exact EvalDistEq.bind_right _ fun e => EvalDistEq.bind_right _ fun f =>
    coin_equal p hash cyclic x policy i j nonce initial e f setup left right same

end DeviceBinding.SharpVec.Honest.Online.Common
