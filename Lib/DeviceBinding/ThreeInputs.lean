-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.ThreeLayouts
import DeviceBinding.DatePmLiveDisjoint
import DeviceBinding.SharpVecIssue

/-! No change in credential values is needed to satisfy the keyed
numerator test. At least one of two nonzero holder scalars works.
This is existence for the functional example, not a holder distribution. -/

namespace DeviceBinding.DatePm.Three
open Socket Star AcceptedTranscript AcceptedTranscript.FourWallet
open SharpVec.WithPm AnonymousEnrollment
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable (p : Parameters) (n : Nonce)
    (gens : Socket.Credential.SharpVec.Bases BlsG1 6)
    (issuer : BlsG1) (domain : Octets)

local notation "K" => (keyed (Disjoint.ps p) gens issuer domain)
local notation "D" => (Disjoint.ps p)
local notation "B" => (Disjoint.bbs p n)


open Socket.Credential.SharpVec (signedPoint Bases)
open SharpVec.Honest

theorem holder (b : Bases BlsG1 6) (ne : b.holderBase ≠ 0) (m : Fin 6 → BLSScalar) :
    ∃ h : BLSScalar, h ≠ 0 ∧ signedPoint b (h • b.holderBase) m ≠ 0 := by
  by_cases z : signedPoint b ((1 : BLSScalar) • b.holderBase) m = 0
  · refine ⟨2,by decide,fun t => ne ?_⟩
    have e : (2 : BLSScalar) • b.holderBase = (1 : BLSScalar) • b.holderBase :=
      add_left_cancel (add_right_cancel (t.trans z.symm))
    rw [two_smul,one_smul] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  · exact ⟨1,one_ne_zero,z⟩

def policySix : Policy 6 BLSScalar :=
  ⟨fun m _ => decide (m 2 ≠ 0 ∧ m 3 ≠ 0),id⟩

theorem policy_all (m : Fin 6 → BLSScalar) (point : BlsG1) :
    policySix.admits m point = true ↔ admits K (D).pm m := by
  change decide (m 2 ≠ 0 ∧ m 3 ≠ 0) = true ↔ _
  rw [decide_eq_true_iff]
  exact ⟨Disjoint.seeds m,fun a => ⟨a 0,a 1⟩⟩

theorem usable (x : BLSScalar) (setup : Setup K x)
    (m : Fin 6 → BLSScalar) (ok : (D).Ready m) :
    ∃ h : BLSScalar, Admissible K policySix m (h • gens.holderBase) h := by
  obtain ⟨h,nz,numer⟩ := holder (K).bases setup.holderBase m
  exact ⟨h,(policy_all p gens issuer domain m _).mpr (Disjoint.seeds m ok.admits),
    nz,rfl,numer,ok.lo,ok.hi⟩

end DeviceBinding.DatePm.Three
