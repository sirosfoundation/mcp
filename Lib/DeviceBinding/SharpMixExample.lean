-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixController

/-! A nonempty support test for honest random enrollment on the overlapping six-field layout. The witness below selects a supported draw only in the proof. -/
namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online SharpVec.WithPm
open Socket.Credential OracleComp OracleSpec ENNReal SharpVec.WithPm.Mixed
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable (p : Parameters) (u : BLSScalarˣ)
local notation "C" => install p u
local notation "F" => DatePm.Example.pmPort p
variable [DecidableEq (SharpVec.Address 6 2 1)]
theorem liveDraw :
    ∃ (m : Record) (v : BLSScalarˣ) (z : Memory 1 Unit) (r : Signature),
      m 1 = 1 ∧ m 2 ≠ m 1 ∧
      let i : Item 6 BLSScalar := (v.val,v.val • (C).bases.holderBase,m)
      ((.reserve 0 i,z) ∈ support (prepare C F policy ⟨(),fun _ => none,none⟩ (.reserve 0 m))) ∧
      z.privateKeys 0 = some v ∧ allowed C F policy i ∧
      some r ∈ support (Mixed.sign C u policy i) := by
  obtain ⟨m,diff,one,_,_,ok,extra⟩ := nonempty p u
  let v : BLSScalarˣ := Units.mk0 _ (scalar p m)
  have E : Honest.issue C u policy m (publicHolder p m) 0 ≠ none := by
    rw [Ne,issue_iff C u policy m (publicHolder p m) (holder p m) (key_context p u).1 ok]
    simpa only [add_zero] using u.ne_zero
  obtain ⟨row,hr⟩ := Option.ne_none_iff_exists'.mp E
  let z : Memory 1 Unit := ⟨(),Function.update (fun _ => none) 0 (some v),some 0⟩
  refine ⟨m,v,z,row.reply,one,diff,?_,by simp [z],⟨ok,extra⟩,?_⟩
  · rw [Mixed.fresh _ _ _ _ _ _ rfl,mem_support_bind_iff]
    exact ⟨v,by simp,by rw [support_pure]; rfl⟩
  · rw [Mixed.sign,support_map]
    refine ⟨0,by simp,?_⟩
    exact congrArg (Option.map Entry.reply) hr
end DeviceBinding.DateComparison.Six.Sharp
