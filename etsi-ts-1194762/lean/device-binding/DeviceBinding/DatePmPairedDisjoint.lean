-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmCommonDisclosure

/-! # Two different dates with a common public disclosure and pseudonym
The DATE position is disjoint from both coefficients. Keep both fixed.
Choose the disclosure only after the two hidden suffixes are fixed. -/

namespace DeviceBinding.DatePm.Disjoint
open Socket AcceptedTranscript AcceptedTranscript.FourWallet
open Example (chooseSeed nym)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable (p : Parameters)

def tail (t c : BLSScalar) : Fin 5 → BLSScalar := ![t,c,1,0,0]

theorem getNym (t c d : BLSScalar) :
    (ps p).polynomial (prependValue (tail t c) d) =
      (c + p.z) • p.op := by
  change Pseudonym.polynomialValue p.z (fun i : Fin 2 =>
    prependValue (tail t c) d (slots (order i))) • p.op = _
  rw [Pseudonym.polynomialValue, Fin.sum_univ_two]
  change ((c * p.z ^ (0 : ℕ)) + 1 * p.z ^ (1 : ℕ)) • p.op = _
  simp

theorem readyPair (t c d : BLSScalar) (_tc : t ≠ 0) (nz : c ≠ 0) (hi : t.val ≤ 40176)
    (nymOK : (c + p.z) • p.op ≠ 0)
    (nymDiff : (c + p.z) • p.op ≠ p.bp₁) :
    (ps p).Ready (prependValue (tail t c) d) := by
  have base : p.bp₁ ≠ 0 := fun eq => (readBlsG1_checked p.bpRead).2.1 rfl (congrArg Subtype.val eq)
  refine ⟨show policyOK (prependValue (tail t c) d) from ⟨nz,one_ne_zero⟩,
    Nat.zero_le _,hi,by decide,p.op_ne,base,?_,?_⟩
  · exact ne_of_eq_of_ne (getNym p t c d) nymOK
  · exact ne_of_eq_of_ne (getNym p t c d) nymDiff

theorem twoFeasible :
    ∃ M V : Fin 6 → BLSScalar, M 0 = V 0 ∧ M 1 ≠ V 1 ∧
      (ps p).Ready M ∧ (ps p).Ready V ∧ Bm p.gen p.domain M ≠ 0 ∧
      Bm p.gen p.domain V ≠ 0 ∧ (ps p).polynomial M = (ps p).polynomial V := by
  obtain ⟨c,small,nz,neq⟩ := chooseSeed p
  have hc : c ≠ 0 := by rcases small with rfl|rfl|rfl <;> decide
  obtain ⟨d,x,y⟩ := chooseBoth p (tail 7 c) (tail 8 c)
  exact ⟨prependValue (tail 7 c) d,prependValue (tail 8 c) d,rfl,show (7 : BLSScalar) ≠ 8 by decide,
    readyPair p 7 c d (by decide) hc (by decide) nz neq,
    readyPair p 8 c d (by decide) hc (by decide) nz neq,
    x,y,by rw [getNym,getNym]⟩

end DeviceBinding.DatePm.Disjoint
