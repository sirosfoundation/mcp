-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmDisjoint
import DeviceBinding.BbsDatePmCompleteness
import DeviceBinding.G2IssuedVector

/-! # Real BBS layout for the disjoint three-entry fixture

One raw scalar disclosure, five hidden signed coordinates, three
committed values. This covers every actual preparation, not only
ones observed after an accepted attempt. -/

namespace DeviceBinding.DatePm.Disjoint
open AcceptedTranscript AcceptedTranscript.FourWallet Socket Socket.Credential Star
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open AnonymousEnrollment
variable (p : Parameters) (n : Nonce)
open AcceptedTranscript.G2 BbsVectorPrivacy
variable (M : Fin 6 → BLSScalar) (d : BindingDigest)
local notation "B" => BbsDatePm.Config.toConfig (bbs p n)

def shown : Fin 6 → Bool := fun i => decide (i = 0)
def inputs : HolderInputs 6 3 :=
  ⟨⟨M,slots,0⟩,shown,p.domain,p.bp₂,p.x • p.bp₂⟩

noncomputable def indexPlan : IndexPlan ((B).request n.val) shown 5 where
  hidden := Fin.succ
  enumeration := by decide
  committedPos := Fin.castLE (by decide)
  committed := by intro i; fin_cases i <;> rfl
  ordered := by
    change (List.ofFn fun i => (slots i).val).Pairwise (· < ·)
    decide
  bound := by decide
  count := by decide

noncomputable def single : (B).Single 5 where
  nonce := ⟨n.val,by rw [n.property]; decide⟩
  digest := d
  disclosed := [(0,M 0)]
  visible := (inputs p M).disclosed
  stmt := (inputs p M).statement ((B).request n.val) (indexPlan p n)
  cyclic := p.cyclic

noncomputable def witness (a : BlsG1) (e : BLSScalar) :=
  (inputs p M).witness ((B).request n.val) (indexPlan p n) a e

noncomputable def registered (v : Fin 3 → BlsG1) :
    ((single p n M d).install v).Registered := by
  refine ⟨fun a => ?_,rfl,rfl,?_,?_,?_⟩
  · let h := (inputs p M).layout ((B).request n.val) (indexPlan p n) a
    exact ⟨h.hidden,h.enumeration,h.positions,h.committed,h.generators,h.visible,h.pedersen,
      rfl,h.ordered,h.bound,h.count,h.countBound⟩
  · intro a
    rfl
  · exact List.nodup_singleton _
  · change [(0 : Fin 6)].Disjoint [1,2,3]
    simp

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

end DeviceBinding.DatePm.Disjoint
