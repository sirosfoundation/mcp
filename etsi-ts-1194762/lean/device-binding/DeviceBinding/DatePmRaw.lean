-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DatePmFeasible

/-! # A common raw record with two different nonzero coefficients

The typed PS request is ready for online issuance. The BBS routine
accepts the same vector at a nonzero exponent. Neither signature is
an input to the construction. -/

namespace DeviceBinding.DatePm.Example
open AcceptedTranscript AcceptedTranscript.FourWallet Socket Socket.Credential Star
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

open AnonymousEnrollment
variable (p : Parameters) (n : Nonce)

theorem exponent : ∃ e : BLSScalar, e ≠ 0 ∧ p.x + e ≠ 0 := by
  by_cases h : p.x + 1 = 0
  · refine ⟨2,by decide,?_⟩
    exact fun eq => (by decide : (2 : BLSScalar) ≠ 1) (add_left_cancel (eq.trans h.symm))
  · exact ⟨1,one_ne_zero,h⟩

theorem feasible :
    ∃ (M : Fin 6 → BLSScalar) (a : BlsG1) (e : BLSScalar),
      M 1 ≠ M 2 ∧ M 2 = 1 ∧
      (ps p).Ready M ∧ (bbs p n).admits M ∧
      e ≠ 0 ∧ p.x + e ≠ 0 ∧ Bm p.gen p.domain M ≠ 0 ∧
      checkedBbsSign (bbs p n).setup.generators (bbs p n).issuer.domain p.x e M = some (a,e) ∧
      SigEq (bbs p n).setup.generators (bbs p n).issuer.domain p.x M a e := by
  obtain ⟨c,small,nz,neq⟩ := chooseSeed p
  obtain ⟨d,num⟩ := numerator p c
  obtain ⟨e,ne,den⟩ := exponent p
  have hc : c ≠ 0 ∧ c ≠ 1 := by rcases small with rfl|rfl|rfl <;> decide
  have policy : policyOK (record c d) := ⟨hc.1,one_ne_zero⟩
  have base : p.bp₁ ≠ 0 := fun eq => (readBlsG1_checked p.bpRead).2.1 rfl (congrArg Subtype.val eq)
  have both := checkedBbsSign_success p.gen p.domain p.x e (record c d) p.x_ne ne den num
  refine ⟨record c d,_,e,hc.2,rfl,?_,policy,ne,den,num,both⟩
  refine ⟨policy,?_,?_,by decide,p.op_ne,base,?_,?_⟩
  · exact Nat.zero_le _
  · change (1 : BLSScalar).val ≤ 40176
    decide
  · exact ne_of_eq_of_ne (computed p c d) nz
  · exact ne_of_eq_of_ne (computed p c d) neq

end DeviceBinding.DatePm.Example
