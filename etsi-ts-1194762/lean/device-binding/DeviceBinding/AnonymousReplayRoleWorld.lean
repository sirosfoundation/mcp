-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousReplayAddressSpace
import DeviceBinding.AuxiliaryPublicRouter

/-! # Serving the registered transfer, link and PA replay coordinates

The base and trial rows are addressed in one physical SHA table. A transfer
trial can replace an entire row of repetition cells in one pass. Every raw SHA
query, including an arbitrary message presented for signing, follows the same
registered parser and address rule.
-/
namespace DeviceBinding.AnonymousEnrollment
open SharedShaXmd SharedShaReplay SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd

variable {limbs reps : Nat}

def tagRole (trial : Nat) (take : RawRole limbs reps → Bool) (role : RawRole limbs reps) : Nat :=
  if take role then trial+1 else 0

def worldAtRoles (H : ByteArray → BindingDigest) (trial : Nat) (take : RawRole limbs reps → Bool) :
    World limbs reps := (coordinates limbs reps).symm fun role =>
      H (replayAddress (tagRole trial take role) (byteOf role))

def routeRoles (trial : Nat) (take : RawRole limbs reps → Bool) (msg : ByteArray) : ByteArray :=
  replayAddress (((readRole limbs reps msg).map (tagRole trial take)).getD 0) msg

theorem roleWorld_hash (fits : limbs*reps ≤ 65536) (H : ByteArray → BindingDigest)
    (trial : Nat) (take : RawRole limbs reps → Bool) (msg : ByteArray) :
    sha (H ∘ replayAddress 0) (worldAtRoles H trial take) msg = H (routeRoles trial take msg) := by
  rw [dispatch fits]
  cases h : readRole limbs reps msg with
  | none => simp [routeRoles,h]
  | some role =>
    have atCell : cell (worldAtRoles H trial take) role =
        H (replayAddress (tagRole trial take role) (byteOf role)) :=
      congrFun ((coordinates limbs reps).apply_symm_apply _) role
    simp only [routeRoles,h,Option.map_some,Option.getD_some,atCell]
    rw [role_sound fits msg role h]

def takeLimb (d : BindingDigest) (j : Fin limbs) : RawRole limbs reps → Bool
  | .inl (e,i,_) => decide ((e,i) = (d,j))
  | .inr _ => false

/-- All repetition cells of precisely the selected limb use fresh physical
addresses; the canonical parser selects the same limb on arbitrary byte input. -/
theorem transferTrial_words (fits : limbs*reps ≤ 65536) (trial : Nat) (d : BindingDigest)
    (j : Fin limbs) (e : BindingDigest) (i : Fin limbs) (t : Fin reps) :
    routeRoles trial (takeLimb (reps := reps) d j) (transferAddress e i t) =
      replayAddress (if (e,i) = (d,j) then trial+1 else 0) (transferAddress e i t) := by
  have parsed := role_bytes fits (Sum.inl (e,i,t))
  change readRole limbs reps (transferAddress e i t) = some (.inl (e,i,t)) at parsed
  simp [routeRoles,parsed,tagRole,takeLimb]

end DeviceBinding.AnonymousEnrollment
