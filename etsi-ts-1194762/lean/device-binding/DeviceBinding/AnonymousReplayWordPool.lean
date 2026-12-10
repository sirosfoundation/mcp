-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousReplayRoleWorld
import DeviceBinding.AnonymousReplayTableConcrete

/-! The search samples a list of words and reuses it at different
candidate sites. A native reduction deliberately uses the same fresh
physical addresses for those words. Every *single run* still answers all
public reads and signing requests with its one consistently routed table. -/
namespace DeviceBinding.AnonymousEnrollment
open SharedShaXmd SharedShaReplay SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.AuxiliaryTransfer

/-- The family selects the pool (transfer, field or BBS); the coordinate
is the repetition number for transfer and zero for a scalar pool. -/
def poolKey (family trial coordinate : Nat) : ByteArray :=
  replayAddress (trial+1) (replayAddress family (replayAddress coordinate ByteArray.empty))

theorem poolKey_inj (f g i j x y : Nat) :
    poolKey f i x = poolKey g j y ↔ f = g ∧ i = j ∧ x = y := by
  simp [poolKey,replayAddress_eq_iff,and_comm,and_left_comm]

theorem poolKey_ne_base (f i x : Nat) (msg : ByteArray) : poolKey f i x ≠ replayAddress 0 msg := by
  simp [poolKey,replayAddress_eq_iff]

def transferPoolRoute {limbs reps : Nat} (trial : Nat) (d : BindingDigest) (j : Fin limbs)
    (bytes : ByteArray) : ByteArray :=
  match readTransfer limbs reps bytes with
  | some (e,i,t) => if (e,i) = (d,j) then poolKey 0 trial t.val else replayAddress 0 bytes
  | none => replayAddress 0 bytes

/-- Every limb uses the identical list of candidate vectors. Within one
transfer trial only the registered repetition cells for that limb change. -/
theorem transferPoolRoute_exact {limbs reps : Nat} (H : ByteArray → BindingDigest)
    (outside : ByteArray → BindingDigest) (blocks : Blocks limbs reps)
    (base : joined outside blocks = H ∘ replayAddress 0) (trial : Nat) (d : BindingDigest) (j : Fin limbs) :
    joined outside (Function.update blocks (d,j) (fun t => H (poolKey 0 trial t.val))) =
      H ∘ transferPoolRoute (reps := reps) trial d j := by
  funext msg
  have original := congrFun base msg
  cases h : readTransfer limbs reps msg with
  | none => simpa [joined,transferPoolRoute,h,Function.comp_apply] using original
  | some pos =>
    rcases pos with ⟨e,i,t⟩
    by_cases same : (e,i) = (d,j)
    · simp [joined,transferPoolRoute,h,same]
    · simpa [joined,transferPoolRoute,h,same,Function.update_of_ne] using original

def scalarPoolRoute (family trial : Nat) (selected msg : ByteArray) : ByteArray :=
  if msg = selected then poolKey family trial 0 else replayAddress 0 msg

/-- This covers link, separate-PA and BBS XMD first blocks. The selected
seed depends on the original presentation, whereas the fresh scalar does not. -/
theorem scalarPoolRoute_exact (H : ByteArray → BindingDigest) (family trial : Nat)
    (dst : ByteArray) (outside : ByteArray → BindingDigest) (words : SeedTable)
    (base : joinFirst outside dst words = H ∘ replayAddress 0) (selected : BindingDigest) :
    joinFirst outside dst (Function.update words selected (H (poolKey family trial 0))) =
      H ∘ scalarPoolRoute family trial (blockKey selected.val 1 dst) := by
  rw [join_update,base]
  funext msg
  by_cases eq : msg = blockKey selected.val 1 dst <;> simp [scalarPoolRoute,eq,Function.update_of_ne]

end DeviceBinding.AnonymousEnrollment
