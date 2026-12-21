-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Holders.Controller
import DeviceBinding.SharpMixEligible
import DeviceBinding.DatePmPairedOverlap
import DeviceBinding.SharpMixSix

/-! A supported single holder draw for two different ready records at every
registered issuer. The finite choice below only witnesses support. -/
namespace DeviceBinding.DateComparison.Six.Sharp.Group
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online SharpVec.WithPm
open Socket.Credential OracleComp OracleSpec ENNReal SharpVec.WithPm.Mixed
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable (p : Parameters) (u : BLSScalarˣ)
local notation "C" => install p u
local notation "F" => DatePm.Example.pmPort p
private def numerator (a : BLSScalar) (m : Record) :=
  Socket.Credential.SharpVec.signedPoint (C).bases (a • p.op) m
local notation "num" => numerator p u

private theorem unique_bad (M : Record) (a b : BLSScalar)
    (ha : num a M = 0) (hb : num b M = 0) : a = b := by
  unfold numerator Socket.Credential.SharpVec.signedPoint at ha hb
  have E : a • p.op = b • p.op := add_left_cancel (add_right_cancel (ha.trans hb.symm))
  exact smul_left_injective BLSScalar p.op_ne E

theorem commonKey (M V : Record) :
    ∃ x : BLSScalarˣ, num x M ≠ 0 ∧ num x V ≠ 0 := by
  by_contra bad
  push Not at bad
  have either (a : BLSScalar) (ha : a ≠ 0) : num a M = 0 ∨ num a V = 0 := by
    exact or_iff_not_imp_left.mpr (bad (Units.mk0 a ha))
  have A := either 1 (by decide)
  have B := either 2 (by decide)
  have D := either 3 (by decide)
  have e12 : (1 : BLSScalar) ≠ 2 := by decide
  have e13 : (1 : BLSScalar) ≠ 3 := by decide
  have e23 : (2 : BLSScalar) ≠ 3 := by decide
  have U := unique_bad p u
  rcases A with a|a <;> rcases B with b|b <;> rcases D with d|d <;>
    first | exact e12 (U _ _ _ a b) | exact e13 (U _ _ _ a d) | exact e23 (U _ _ _ b d)

def item (v : BLSScalarˣ) (m : Record) : Item 6 BLSScalar := (v.val,v.val • p.op,m)

theorem supported (v : BLSScalarˣ) (m : Record) (ok : allowed C F policy (item p v m)) :
    ∃ r : Signature, some r ∈ support (Mixed.sign C u policy (item p v m)) := by
  have E : Honest.issue C u policy m (v.val • p.op) 0 ≠ none := by
    rw [Ne,issue_iff C u policy m (v.val • p.op) v.val (key_context p u).1 ok.1]
    simpa only [add_zero] using u.ne_zero
  obtain ⟨entry,h⟩ := Option.ne_none_iff_exists'.mp E
  refine ⟨entry.reply,?_⟩
  rw [Mixed.sign,support_map]
  exact ⟨0,by simp,congrArg (Option.map Entry.reply) h⟩

theorem twoFeasible :
    ∃ (m w : Record) (v : BLSScalarˣ) (r s : Signature), m 1 ≠ w 1 ∧ m 0 = w 0 ∧
      (DatePm.Ordered.ps p).polynomial m = (DatePm.Ordered.ps p).polynomial w ∧
      allowed C F policy (item p v m) ∧ allowed C F policy (item p v w) ∧
      some r ∈ support (Mixed.sign C u policy (item p v m)) ∧
      some s ∈ support (Mixed.sign C u policy (item p v w)) := by
  obtain ⟨m,w,d,ne,a,b,_,_,eq⟩ := DatePm.Ordered.twoFeasible p
  obtain ⟨v,mv,wv⟩ := commonKey p u m w
  have am := (eligible p u m v a).mpr mv
  have aw := (eligible p u w v b).mpr wv
  obtain ⟨r,R⟩ := supported p u v m am
  obtain ⟨s,S⟩ := supported p u v w aw
  exact ⟨m,w,v,r,s,ne,d,eq,am,aw,R,S⟩

end DeviceBinding.DateComparison.Six.Sharp.Group
