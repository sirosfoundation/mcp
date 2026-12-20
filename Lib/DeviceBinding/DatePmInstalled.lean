-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmOrdered
import DeviceBinding.G2IssuedVector

/-! # Real BBS layout for the overlapping three-entry fixture

One raw scalar disclosure, five hidden signed coordinates, two
committed values. This covers every actual preparation, not only
ones observed after an accepted attempt. -/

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

def shown : Fin 6 → Bool := fun i => decide (i = 0)
def inputs : HolderInputs 6 2 :=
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

noncomputable def registered (v : Fin 2 → BlsG1) :
    ((single p n M d).install v).Registered := by
  refine ⟨fun a => ?_,rfl,rfl,?_,?_,?_⟩
  · let h := (inputs p M).layout ((B).request n.val) (indexPlan p n) a
    exact ⟨h.hidden,h.enumeration,h.positions,h.committed,h.generators,h.visible,h.pedersen,
      rfl,h.ordered,h.bound,h.count,h.countBound⟩
  · intro a
    rfl
  · exact List.nodup_singleton _
  · change [(0 : Fin 6)].Disjoint [1,2]
    simp

end DeviceBinding.DatePm.Ordered
