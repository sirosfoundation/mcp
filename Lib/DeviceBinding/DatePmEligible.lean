-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmInstalled
import DeviceBinding.BbsDatePmCompleteness

/-! # Use the same raw credential in the two different signing laws

The group and domain parameters remain provisioned. Neither the PS
signature nor the predicate that a BBS proof passes is an input. -/

namespace DeviceBinding.DatePm.Ordered
open AcceptedTranscript AcceptedTranscript.FourWallet Socket Socket.Credential Star
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open AnonymousEnrollment
variable (p : Parameters) (n : Nonce)
open AcceptedTranscript.G2 BbsVectorPrivacy
variable (M : Fin 6 → BLSScalar) (d : BindingDigest)
local notation "B" => BbsDatePm.Config.toConfig (bbs p n)
variable (a : BlsG1) (e : BLSScalar)
local notation "S" => single p n M d
local notation "W" => witness p n M a e
local notation "C" => bbs p n

theorem eligible (h : (ps p).Ready M) (ne : e ≠ 0) (num : Bm p.gen p.domain M ≠ 0)
    (sig : SigEq p.gen p.domain p.x M a e) :
    (S).Eligible (W) p.x := by
  have rel := (inputs p M).related ((B).request n.val) (indexPlan p n)
    p.x e a sig rfl p.x_ne ne num rfl
  exact ⟨rel.toIssued,rfl,h.lo,h.hi⟩

theorem same_seed (j : Fin 2) :
    ((C).seedOpen S W j).1 =
      (ps p).encode (M ((ps p).pos ((ps p).pm.positions j))) := by
  fin_cases j <;> rfl

theorem same_nym :
    (C).nym S W = (ps p).polynomial ((ps p).encode ∘ M) := by
  unfold BbsDatePm.Config.nym
  rw [show (fun i => ((C).seedOpen S W i).1) =
    (fun j => (ps p).encode (M ((ps p).pos ((ps p).pm.positions j)))) from
      funext (same_seed p n M d a e)]
  rfl

theorem valid (h : (ps p).Ready M) : (C).ValidSeed S W := by
  refine ⟨h.count,h.op,h.bp,?_,?_,?_⟩
  · rw [same_nym]
    exact h.nz
  · rw [same_nym]
    exact h.diff
  · intro j
    rw [same_seed]
    exact (ps p).seedRule M h.admits j

end DeviceBinding.DatePm.Ordered
