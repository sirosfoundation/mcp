-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryTransferRaw
import DeviceBinding.ShakeForkAnchor
import DeviceBinding.ShakeForkRegisteredCounting

/-! Transfer replays vary the signed limb's SHA bytes. Both the actual device
message input and its binding frame are disjoint from every such byte string.
Any same-root ambiguity is therefore a collision in one common table. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryTransfer
open ShakeFork Socket CanonicalFourSlot

private theorem joined_outside {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (b : Blocks limbs reps) (key : ByteArray)
    (disjoint : ∀ d (j : Fin limbs) (t : Fin reps), key ≠ transferAddress d j t) :
    joined outside b key = outside key := by
  cases h : readTransfer limbs reps key with
  | none => simp [joined, h]
  | some site =>
    obtain ⟨d,j,t⟩ := site
    exact (disjoint d j t ((readTransfer_spec fits key d j t).mp h)).elim

theorem joined_device_message {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (b : Blocks limbs reps) (s n hn : ByteArray) :
    joined outside b (deviceMessageAddress s n hn) = outside (deviceMessageAddress s n hn) :=
  joined_outside fits outside b _ (fun d j t => deviceMessageAddress_ne_transfer s n hn d j t)

theorem joined_outer {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (b : Blocks limbs reps) (inner : BindingDigest)
    (tail : DeviceBindingTailBytes) :
    joined outside b (bindingAddress inner tail) = outside (bindingAddress inner tail) :=
  joined_outside fits outside b _ (fun d j t => bindingAddress_ne_transferAddress inner d tail j t)

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem same_anchor_of_transfer_replay (fits : limbs * cfg.reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (base replay : Blocks limbs cfg.reps)
    (parsed : ParsedBindingTail pg v) (a b : Out)
    (message : ∃ s n hn, innerMessage pg v b = deviceMessageAddress s n hn)
    (rootEq : selectedRoot pg v (joined outside base) parsed a =
      selectedRoot pg v (joined outside replay) parsed b) :
    (v.device.statement a = v.device.statement b ∧ v.device.first a = v.device.first b) ∨
      collideAt (joined outside base) (innerMessage pg v a) (innerMessage pg v b) ∨
      collideAt (joined outside base) (outerInput pg v (joined outside base) parsed a)
        (outerInput pg v (joined outside base) parsed b) := by
  obtain ⟨s,n,hn,hmessage⟩ := message
  have atInner : joined outside base (innerMessage pg v b) = joined outside replay (innerMessage pg v b) := by
    rw [hmessage, joined_device_message fits, joined_device_message fits]
  have atRoot : selectedRoot pg v (joined outside base) parsed b = selectedRoot pg v (joined outside replay) parsed b := by
    unfold selectedRoot
    rw [atInner, joined_outer fits, joined_outer fits]
  exact sameRoot_anchor_or_collision pg v (joined outside base) parsed a b (rootEq.trans atRoot.symm)

end DeviceBinding.SharedShaReplay.AuxiliaryTransfer
