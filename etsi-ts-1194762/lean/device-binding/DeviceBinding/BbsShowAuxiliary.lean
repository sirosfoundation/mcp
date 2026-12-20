-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsShowFee
import DeviceBinding.BbsDrawRefusal

/-! One independent, admissible request with a fresh unused scalar at coordinate 3. Coordinate 0 selects a nonvanishing public signing numerator. The other coordinates are fixed. -/

namespace DeviceBinding.BbsShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open AnonymousEnrollment
def vector (u d : BLSScalar) : Record := ![d,1,1,u,0,0]

open Classical in
noncomputable def select (sg : SigGens BlsG1 6) (dom u : BLSScalar) : Record :=
  if Bm sg dom (vector u 0) = 0 then vector u 1 else vector u 0

variable (sg : SigGens BlsG1 6) (dom : BLSScalar)
theorem admitted (u : BLSScalar) :
    DatePm.Example.policyOK (select sg dom u) ∧ select sg dom u 3 = u := by
  unfold select
  split <;> exact ⟨⟨one_ne_zero,one_ne_zero⟩,rfl⟩

theorem numerator (p : Parameters) (u : BLSScalar) :
    Bm p.gen p.domain (select p.gen p.domain u) ≠ 0 := by
  unfold select
  split
  next h =>
    intro h₁
    have H := List.all_eq_true.mp p.distinct.1 (p.gen.H 0)
      (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨0,rfl⟩))
    apply bne_iff_ne.mp (Bool.and_eq_true_iff.mp H).1
    have same := add_left_cancel (show p.gen.P1 + p.domain • p.gen.Q1 + _ =
      p.gen.P1 + p.domain • p.gen.Q1 + _ from (show Bm p.gen p.domain (vector u 1) =
        Bm p.gen p.domain (vector u 0) from h₁.trans h.symm))
    conv_lhs at same => rw [Fin.sum_univ_succ]
    conv_rhs at same => rw [Fin.sum_univ_succ]
    have rest : (fun i : Fin 5 => vector u 1 i.succ • p.gen.H i.succ) =
        (fun i : Fin 5 => vector u 0 i.succ • p.gen.H i.succ) := by
      funext i
      fin_cases i <;> rfl
    rw [rest] at same
    have hd : (1 : BLSScalar) • p.gen.H 0 = (0 : BLSScalar) • p.gen.H 0 :=
      add_right_cancel same
    simpa using hd
  next h => exact h

noncomputable def auxiliary := select sg dom <$> BbsDraw.exponents

theorem atom (v : Record) :
    Pr{let m ← auxiliary sg dom}[m = v] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  rw [auxiliary,prEvent_map,← BbsDraw.point (v 3)]
  exact prEvent_mono _ _ _ fun u eq =>
    (admitted sg dom u).2.symm.trans (congrFun eq 3)

theorem supplied (p : Parameters) {m : Record} (hm : m ∈ support (auxiliary p.gen p.domain)) :
    DatePm.Example.policyOK m ∧ Bm p.gen p.domain m ≠ 0 ∧
    Pr{let d ← BbsDraw.exponents}[checkedBbsSign p.gen p.domain p.x d m = none] =
      2 / (blsOrder : ℝ≥0∞) := by
  rw [auxiliary,support_map] at hm
  obtain ⟨u,_,rfl⟩ := hm
  exact ⟨(admitted _ _ _).1,numerator p u,BbsDraw.refused _ _ _ _ p.x_ne (numerator p u)⟩

end DeviceBinding.BbsShows
