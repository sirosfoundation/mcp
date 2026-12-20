-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSixProfile

/-! Any vector admitted by the two public installations with date
equal to one has a nonzero keyed signing numerator for one of two
public holder points. The choice can be made before the issuer draw.
A refusal on a cancelling signing exponent remains possible. -/

namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online
open Socket.Credential.SharpVec (signedPoint sum)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false

variable (p : Parameters) (M : Record)

def holder : BLSScalar :=
  if signedPoint (install p 1).bases ((1 : BLSScalar) • p.op) M = 0 then 2 else 1

def publicHolder : BlsG1 := holder p M • p.op

theorem scalar : holder p M ≠ 0 := by
  unfold holder
  split <;> decide

theorem point : publicHolder p M ≠ 0 := smul_ne_zero (scalar p M) p.op_ne

theorem numerator_ne (k : BLSScalarˣ) :
    signedPoint (install p k).bases (publicHolder p M) M ≠ 0 := by
  change signedPoint (install p 1).bases (holder p M • p.op) M ≠ 0
  unfold holder
  split
  next h =>
    intro h₂
    have same := (h₂.trans h.symm)
    unfold signedPoint at same
    have eq : (2 : BLSScalar) • p.op = (1 : BLSScalar) • p.op :=
      add_left_cancel (add_right_cancel same)
    exact smul_ne_zero (by decide : (2 : BLSScalar) - 1 ≠ 0) p.op_ne
      (by rw [sub_smul,eq,sub_self])
  next h => exact h

theorem matched (k : BLSScalarˣ) (pk : VectorKey) (n : Nonce) :
    ((registration p).policy (install p k)).admits M (publicHolder p M) = true ↔
      (bb p n).admits M ∧ (pp p pk).admits M := by
  change decide (M 1 ≠ 0 ∧ M 2 ≠ 0) = true ↔
    (M 1 ≠ 0 ∧ M 2 ≠ 0) ∧ (M 1 ≠ 0 ∧ M 2 ≠ 0)
  rw [decide_eq_true_iff,and_self]

variable (one : M 1 = 1) (adm : (config p).admits M)
include one adm

theorem admissible (k : BLSScalarˣ) :
    Admissible (install p k) policy M (publicHolder p M) (holder p M) := by
  refine ⟨decide_eq_true adm,scalar p M,rfl,numerator_ne p M k,Nat.zero_le _,?_⟩
  change (M 1).val ≤ 40176
  rw [one]
  decide

theorem advance (k : BLSScalarˣ) (e : BLSScalar) :
    let q := install p k
    (issue q k policy M (publicHolder p M) e = none ↔ (k : BLSScalar) + e = 0) ∧
    ((k : BLSScalar) + e ≠ 0 → ∃ a : Entry 6 BLSScalar,
      issue q k policy M (publicHolder p M) e = some a ∧
      Logged q k policy M (publicHolder p M) a ∧
      a.input = (publicHolder p M,M) ∧
      Honest.Ready q (Honest.credential (holder p M) a.input a.reply) k) := by
  have setup := (registration p).setup k
  have ok := admissible p M one adm k
  have E := issue_iff (install p k) k policy M (publicHolder p M) (holder p M) setup ok e
  refine ⟨E,fun h => ?_⟩
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (mt E.mp h)
  exact ⟨a,ha,(exact_entry _ _ _ _ _ _ ha).2,
    ready_of_issue _ _ _ _ _ _ setup ok e ha⟩

end DeviceBinding.DateComparison.Six.Sharp
