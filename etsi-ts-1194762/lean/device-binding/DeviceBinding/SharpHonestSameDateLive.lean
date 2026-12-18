-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestSameDate

/-! Probability of actually seeing both rows under the public two-call
client. The experiment retains all issuer draws, signing refusals and
successful responses. The selection test is a property of the two-row
outcomes of this experiment. -/

namespace DeviceBinding.SharpDate.Honest.Online.SameDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Common (Holder Replies requests signedRow)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (b : Fixture.Basis)
local notation "R" => Privacy.PairTest.registration b
local notation "D" => Fixture.request
local notation "pk₂" => (2 : BLSScalar) • b.g

variable (k : BLSScalarˣ)
local notation "P" => Registration.parameters (R) k
local notation "L" => Registration.policy (R) (P)
local notation "C" => challenge (P) k (L) (client b)
local notation "M" => Registration.sampled (R) (client b)
local notation "I" => issue (P) k (L) 1 b.g
local notation "J" => issue (P) k (L) 1 (pk₂)

def Both (y : Replies × Log ℕ) : Prop :=
  ∃ a c : Entry ℕ, y.1 = (some a.reply,some c.reply) ∧ y.2 = [a,c] ∧ Rows b k a c

def result (e f : BLSScalar) : Replies × Log ℕ :=
  (Common.receipts (P) k (L) (left b) (right b) e f,
    successful (P) k (L) (Common.ledger (left b) (right b) e f))

theorem law :
    C = (do
      let e ← $ᵗ BLSScalar
      let f ← $ᵗ BLSScalar
      pure (result b k e f)) := by
  rw [challenge,client,Common.requests_law,map_bind]
  simp only [map_bind,map_pure,result]

theorem both_iff (e f : BLSScalar) :
    Both b k (result b k e f) ↔ I e ≠ none ∧ J f ≠ none := by
  have eq : (result b k e f).2 = (I e).toList ++ (J f).toList :=
    Common.ledger_log (P) k (L) (left b) (right b) e f
  constructor
  · rintro ⟨a,c,_,entries,_⟩
    rw [eq] at entries
    cases i : I e <;> cases j : J f <;> simp [i,j] at entries ⊢
  · rintro ⟨i,j⟩
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp i
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp j
    refine ⟨a,c,?_,by rw [eq,ha,hc]; rfl,records b k e f ha hc⟩
    simp [result,Common.receipts,reply,entry,Holder.ask,left,right,ha,hc]

theorem probability :
    Pr{let z ← C}[Both b k z] = (1 - fee) ^ 2 := by
  classical
  obtain ⟨a,c⟩ := admissible b k
  have l := issue_loss (P) D k (L) 1 b.g 1 1 ((R).setup k) a
  have r := issue_loss (P) D k (L) 1 (pk₂) 2 1 ((R).setup k) c
  rw [law,pow_two,prEvent_bind_eq_tsum,← l,← prEvent_not_eq_one_sub,
    prEvent_eq_tsum_ite _ (fun e => ¬ I e = none),← ENNReal.tsum_mul_right]
  refine tsum_congr fun e => ?_
  by_cases h : I e = none
  · rw [ite_eq_right (not_not.mpr h),zero_mul]
    suffices no : Pr{let z ← (do let f ← $ᵗ BLSScalar; pure (result b k e f))}[Both b k z] = 0 by
      rw [no,mul_zero]
    rw [← map_eq_pure_bind,prEvent_map,prEvent_eq_zero_iff]
    exact fun f _ hit => ((both_iff b k e f).mp hit).1 h
  · have one :
        Pr{let z ← (do let f ← $ᵗ BLSScalar; pure (result b k e f))}[Both b k z] =
        1 - Pr{let j ← $ᵗ BLSScalar}[I j = none] := by
      rw [l,← r,← prEvent_not_eq_one_sub]
      simp only [← map_eq_pure_bind,prEvent_map]
      exact prEvent_congr _ _ _ (fun f => (both_iff b k e f).trans (and_iff_right h))
    rw [one,ite_eq_left h,← prEvent_eq_tsum_ite,prEvent_not_eq_one_sub]

theorem sampled_probability :
    Pr{let z ← M}[Both b z.1 z.2] = (1 - fee) ^ 2 := by
  rw [Registration.sampled,prEvent_bind_eq_tsum]
  simp only [prEvent_map,probability]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

theorem positive :
    0 < Pr{let z ← M}[Both b z.1 z.2] := by
  rw [sampled_probability]
  apply pos_iff_ne_zero.mpr
  apply pow_ne_zero
  apply ne_of_gt
  rw [tsub_pos_iff_lt,fee,ENNReal.inv_lt_one]
  exact_mod_cast (by decide : 1 < blsOrder)

end DeviceBinding.SharpDate.Honest.Online.SameDate
