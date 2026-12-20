-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmCommonDisclosure

/-! # Two different dates with a common public disclosure and pseudonym
The DATE position is also the linear coefficient. Adjust the constant term.
Choose the disclosure only after the two hidden suffixes are fixed. -/

namespace DeviceBinding.DatePm.Ordered
open Socket AcceptedTranscript AcceptedTranscript.FourWallet
open Example (chooseSeed nym policyOK order)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable (p : Parameters)

def tail (t c : BLSScalar) : Fin 5 → BLSScalar := ![t,c,0,0,0]

theorem getNym (t c d : BLSScalar) :
    (ps p).polynomial (prependValue (tail t c) d) =
      (c + t * p.z) • p.op := by
  change Pseudonym.polynomialValue p.z (fun i : Fin 2 =>
    prependValue (tail t c) d (slots (order i))) • p.op = _
  rw [Pseudonym.polynomialValue, Fin.sum_univ_two]
  change ((c * p.z ^ (0 : ℕ)) + t * p.z ^ (1 : ℕ)) • p.op = _
  simp

theorem readyPair (t c d : BLSScalar) (tc : t ≠ 0) (nz : c ≠ 0) (hi : t.val ≤ 40176)
    (nymOK : (c + t * p.z) • p.op ≠ 0)
    (nymDiff : (c + t * p.z) • p.op ≠ p.bp₁) :
    (ps p).Ready (prependValue (tail t c) d) := by
  have base : p.bp₁ ≠ 0 := fun eq => (readBlsG1_checked p.bpRead).2.1 rfl (congrArg Subtype.val eq)
  refine ⟨show policyOK (prependValue (tail t c) d) from ⟨tc,nz⟩,
    Nat.zero_le _,hi,by decide,p.op_ne,base,?_,?_⟩
  · exact ne_of_eq_of_ne (getNym p t c d) nymOK
  · exact ne_of_eq_of_ne (getNym p t c d) nymDiff

theorem changeLinear (c : BLSScalar) (hc : c ≠ 0) :
    ∃ t b : BLSScalar, t ≠ 1 ∧ t ≠ 0 ∧ t.val ≤ 40176 ∧ b ≠ 0 ∧
        b + t * p.z = c + p.z := by
  by_cases h : c - p.z = 0
  · refine ⟨3,c-2*p.z,by decide,by decide,by decide,?_,by ring⟩
    rw [← sub_eq_zero.mp h,two_mul,sub_add_cancel_left]
    exact neg_ne_zero.mpr hc
  · exact ⟨2,c-p.z,by decide,by decide,by decide,h,by ring⟩

theorem twoFeasible :
    ∃ M V : Fin 6 → BLSScalar, M 0 = V 0 ∧ M 1 ≠ V 1 ∧
      (ps p).Ready M ∧ (ps p).Ready V ∧ Bm p.gen p.domain M ≠ 0 ∧
      Bm p.gen p.domain V ≠ 0 ∧ (ps p).polynomial M = (ps p).polynomial V := by
  obtain ⟨c,small,nz,neq⟩ := chooseSeed p
  have hc : c ≠ 0 := by rcases small with rfl|rfl|rfl <;> decide
  obtain ⟨t,b,ne,tn,hi,bn,eq⟩ := changeLinear p c hc
  obtain ⟨d,x,y⟩ := chooseBoth p (tail 1 c) (tail t b)
  refine ⟨prependValue (tail 1 c) d,prependValue (tail t b) d,rfl,ne.symm,readyPair p 1 c d one_ne_zero hc (by decide) ?_ ?_,
    readyPair p t b d tn bn hi ?_ ?_,x,y,?_⟩
  · rwa [one_mul]
  · rwa [one_mul]
  · rwa [eq]
  · rwa [eq]
  · rw [getNym,getNym,eq,one_mul]

end DeviceBinding.DatePm.Ordered
