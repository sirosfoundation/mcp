-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DatePmExample
/-! # A feasible date and nonzero coefficients for every provisioned scope

The second coefficient is the date 1. The first coefficient is one
of 2, 3 or 4. At most two of these values can give a forbidden point.
The independent attribute at index zero can make the BBS numerator
nonzero. All endpoint premises on primitive registration remain. -/

namespace DeviceBinding.DatePm.Example
open AcceptedTranscript AcceptedTranscript.FourWallet Socket Socket.Credential Star
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable (p : Parameters)

def record (a d : BLSScalar) : Fin 6 → BLSScalar := ![d,a,1,0,0,0]

def nym (a : BLSScalar) := (a + p.z) • p.op

theorem computed (a d : BLSScalar) : (ps p).polynomial (record a d) = nym p a := by
  change Pseudonym.polynomialValue p.z (fun i : Fin 2 => record a d (slots (order i))) • p.op = _
  rw [Pseudonym.polynomialValue,Fin.sum_univ_two]
  change ((a * p.z ^ (0 : ℕ)) + 1 * p.z ^ (1 : ℕ)) • p.op = _
  simp [nym]

theorem nym_injective : Function.Injective (nym p) := by
  exact fun _ _ he => add_right_cancel (smul_left_injective BLSScalar p.op_ne he)

theorem chooseSeed :
    ∃ a : BLSScalar, (a = 2 ∨ a = 3 ∨ a = 4) ∧ nym p a ≠ 0 ∧ nym p a ≠ p.bp₁ := by
  by_contra! h
  have bad (a : BLSScalar) (inSet : a = 2 ∨ a = 3 ∨ a = 4) :
      nym p a = 0 ∨ nym p a = p.bp₁ := or_iff_not_imp_left.mpr (h a inSet)
  have different (a b : BLSScalar) (diff : a ≠ b) : nym p a ≠ nym p b :=
    fun e => diff (nym_injective p e)
  have d23 := different 2 3 (by decide)
  have d24 := different 2 4 (by decide)
  have d34 := different 3 4 (by decide)
  rcases bad 2 (Or.inl rfl) with h2|h2 <;>
    rcases bad 3 (Or.inr (Or.inl rfl)) with h3|h3 <;>
    rcases bad 4 (Or.inr (Or.inr rfl)) with h4|h4 <;>
    first | exact d23 (h2.trans h3.symm) | exact d24 (h2.trans h4.symm) |
      exact d34 (h3.trans h4.symm)

theorem numerator (a : BLSScalar) :
    ∃ d : BLSScalar, Bm p.gen p.domain (record a d) ≠ 0 := by
  by_cases z : Bm p.gen p.domain (record a 0) = 0
  · refine ⟨1,fun h => ?_⟩
    have H := List.all_eq_true.mp p.distinct.1 (p.gen.H 0)
      (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨0,rfl⟩))
    apply bne_iff_ne.mp (Bool.and_eq_true_iff.mp H).1
    have same := add_left_cancel (show p.gen.P1 + p.domain • p.gen.Q1 + _ =
      p.gen.P1 + p.domain • p.gen.Q1 + _ from (show Bm p.gen p.domain (record a 1) =
        Bm p.gen p.domain (record a 0) from h.trans z.symm))
    conv_lhs at same => rw [Fin.sum_univ_succ]
    conv_rhs at same => rw [Fin.sum_univ_succ]
    have rest : (fun i : Fin 5 => record a 1 i.succ • p.gen.H i.succ) =
        (fun i : Fin 5 => record a 0 i.succ • p.gen.H i.succ) := by
      funext i
      fin_cases i <;> rfl
    rw [rest] at same
    have hd : (1 : BLSScalar) • p.gen.H 0 = (0 : BLSScalar) • p.gen.H 0 :=
      add_right_cancel same
    simpa using hd
  · exact ⟨0,z⟩

end DeviceBinding.DatePm.Example
