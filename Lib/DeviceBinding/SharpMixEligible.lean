-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixEnrollment

/-! Honest readiness for the overlapping installation is tested on the actual random holder point. The policy check on direct requests is independent of this extra check. -/
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online SharpVec.WithPm
open Socket.Credential OracleComp OracleSpec ENNReal SharpVec.WithPm.Mixed
variable (p : Parameters) (u : BLSScalarˣ)
local notation "C" => install p u
local notation "F" => DatePm.Example.pmPort p
theorem eligible (m : Record) (v : BLSScalarˣ) (ok : (DatePm.Ordered.ps p).Ready m) :
    allowed C F policy (v.val,v.val • (C).bases.holderBase,m) ↔
      Socket.Credential.SharpVec.signedPoint (C).bases (v.val • (C).bases.holderBase) m ≠ 0 := by
  refine ⟨fun h => h.1.numerator,fun h => ?_⟩
  exact ⟨⟨decide_eq_true ok.admits,v.ne_zero,rfl,h,ok.lo,ok.hi⟩,
    ⟨DatePm.Ordered.seeds m ok.admits,ok.count,ok.op,ok.bp,ok.nz,ok.diff⟩⟩
end DeviceBinding.DateComparison.Six.Sharp
