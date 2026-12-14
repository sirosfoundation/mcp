-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicFourLoss
import DeviceBinding.ShakeForkRegisteredCounting
import DeviceBinding.SharedShaReplayTarget
import DeviceBinding.SharedShaFieldReader

/-! # Physical challenge projections under a device root substitution -/

namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour

open SharedShaXmd ShakeFork ShakeFork.Counting

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

/-- Only the registered prefix addresses of this one public SHAKE table are needed. -/
def smPrefixes (G : PublicShake) : DigestWords := fun d => G (ShakeProjection.address d)

def smPrefixAddress : BindingDigest ↪ ByteArray :=
  ⟨ShakeProjection.address, ShakeProjection.address_injective⟩

@[simp] theorem smPrefixes_joined (outside : PublicShake) (words : DigestWords) :
    smPrefixes (joinedShake outside words) = words := by
  funext d
  simp [smPrefixes, joinedShake]

/-- Every public read, including any off-domain input, is preserved by the split. -/
theorem joinedShake_smPrefixes (G : PublicShake) : joinedShake G (smPrefixes G) = G := by
  funext key
  unfold joinedShake
  cases h : ShakeProjection.readAddress key with
  | none => rfl
  | some d => exact congrArg G ((ShakeProjection.readAddress_spec _ _).mp h).symm

theorem reply_smBit (cfg : DeviceConfig) (H : PublicSHA) (k : LogicalDeviceKey) :
    (reply cfg H k).smBit = ShakeProjection.bitsEquiv (smPrefixes cfg.shake (fixedRoot H k)) :=
  ShakeProjection.projectVerifier_smBit H cfg.shake cfg.profile cfg.limbs cfg.reps cfg.bits cfg.fits _

theorem substitute_smBit (cfg : DeviceConfig) (H : PublicSHA) (x : DeviceFrame) (w : BindingDigest) :
    (reply cfg (substitute H x.key w) x.key).smBit =
      ShakeProjection.bitsEquiv (smPrefixes cfg.shake w) := by
  rw [reply_smBit, substitute_root]

theorem joined_substitute_smBit (cfg : DeviceConfig) (H : PublicSHA) (x : DeviceFrame)
    (outside : PublicShake) (words : DigestWords) (w : BindingDigest) :
    (reply {cfg with shake := joinedShake outside words} (substitute H x.key w) x.key).smBit =
      ShakeProjection.bitsEquiv (words w) := by
  rw [substitute_smBit]
  exact congrArg ShakeProjection.bitsEquiv (congrFun (smPrefixes_joined outside words) w)

/-- Address family for one limb. A fixed limb suffices for per-limb occupancy. -/
theorem transferFamily_injective {limbs reps : ℕ} (size : limbs * reps ≤ 65536) (j : Fin limbs) :
    Function.Injective (fun p : BindingDigest × Fin reps => transferAddress p.1 j p.2) := by
  rintro ⟨a,i⟩ ⟨b,t⟩ same
  have x := (readTransfer_spec size _ a j i).mpr rfl
  have y := (readTransfer_spec size _ b j t).mpr rfl
  change transferAddress a j i = transferAddress b j t at same
  rw [same, y] at x
  obtain ⟨eq,eq'⟩ := Prod.mk.inj (Option.some.inj x)
  exact Prod.ext eq.symm (Prod.mk.inj eq').2.symm

/-- For every possible replacement root, the high bits come from the original
public SHA at the same transfer bytes. -/
theorem substitute_transfer (H : PublicSHA) (k : LogicalDeviceKey) (w d : BindingDigest)
    {limbs reps : ℕ} (j : Fin limbs) (t : Fin reps) :
    substitute H k w (transferAddress d j t) = H (transferAddress d j t) :=
  Function.update_of_ne (bindingAddress_ne_transferAddress (H k.1) d k.2 j t).symm ..

/-- None of the replay table's scalar B1 addresses or covered binding
addresses can change any direct transfer word. -/
theorem at_transfer {b n : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (outside : PublicSHA) (c : Words n) (d : BindingDigest)
    {limbs reps : ℕ} (j : Fin limbs) (t : Fin reps) :
    sha C number outside c (transferAddress d j t) = outside (transferAddress d j t) := by
  unfold sha
  split
  · rfl
  · rename_i i h
    have e := (located C number _ i).mp h
    unfold address at e
    cases index : number.symm i with
    | inl p =>
      rw [index] at e
      have tag : mixedScalarDST p.1 ∈ publicXmdTags :=
        List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩))
      exact (transfer_not_xmd_block d j t p.2.val 1 _ tag e).elim
    | inr l =>
      rw [index] at e
      obtain ⟨u,tail,eq⟩ := C.formed l
      exact (bindingAddress_ne_transferAddress u d tail j t (eq.symm.trans e.symm)).elim

def transferPrefixes (cfg : DeviceConfig) (fits : cfg.bits ≤ 256) (H : PublicSHA)
    (j : Fin cfg.limbs) (d : BindingDigest) : Fin cfg.reps → Fin (2 ^ cfg.bits) :=
  limbChallenge cfg.bits fits (fun t => H (transferAddress d j t))

theorem transferPrefixes_val (cfg : DeviceConfig) (fits : cfg.bits ≤ 256) (H : PublicSHA)
    (j : Fin cfg.limbs) (d : BindingDigest) (t : Fin cfg.reps) :
    (transferPrefixes cfg fits H j d t).val =
      (H (transferAddress d j t)).val / 2 ^ (256 - cfg.bits) :=
  transferPrefix_value cfg.bits fits _

theorem transferPrefixes_sha {b n : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (outside : PublicSHA) (c : Words n) (cfg : DeviceConfig) (fits : cfg.bits ≤ 256)
    (j : Fin cfg.limbs) :
    transferPrefixes cfg fits (sha C number outside c) j = transferPrefixes cfg fits outside j := by
  funext d
  simp only [transferPrefixes, at_transfer]

theorem reply_transfer (cfg : DeviceConfig) (fits : cfg.bits ≤ 256) (H : PublicSHA)
    (k : LogicalDeviceKey) (j : Fin cfg.limbs) :
    (reply cfg H k).transfer j = transferPrefixes cfg fits H j (fixedRoot H k) := rfl

theorem substitute_transferPrefixes (cfg : DeviceConfig) (fits : cfg.bits ≤ 256) (H : PublicSHA)
    (x : DeviceFrame) (j : Fin cfg.limbs) (w : BindingDigest) :
    (reply cfg (substitute H x.key w) x.key).transfer j = transferPrefixes cfg fits H j w := by
  rw [reply_transfer cfg fits, substitute_root]
  simp only [transferPrefixes, substitute_transfer]

end DeviceBinding.SharedShaReplay.FourEntry.PublicFour
