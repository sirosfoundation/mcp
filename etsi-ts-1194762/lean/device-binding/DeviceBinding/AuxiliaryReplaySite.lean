-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryXmdWitness

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials

private theorem readFirst_b0 (msg dst : ByteArray) : readFirst dst (b0Key msg dst) = none := by
  cases h : readFirst dst (b0Key msg dst) with
  | none => rfl
  | some d => exact (b0Key_ne_blockKey msg dst d.val 1 ((readFirst_spec _ _ _).mp h)).elim

/-- The selected XMD first block changes one public byte address. All callers,
including the verifier and the signer, see this same updated table. -/
theorem fill_at_address {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (w : World limbs reps) (r : Option SMRound)
    (msg : ByteArray) (word : BindingDigest) :
    let rem := roleRemainder outside w r
    let seed := rem (b0Key msg (roleDST r))
    let changed := fillRole w r (Function.update (roleTable w r) seed word)
    sha outside changed =
      Function.update (sha outside w) (firstAddress (sha outside w) msg (roleDST r)) word := by
  intro rem seed changed
  have original : fillRole w r (roleTable w r) = w := by cases r <;> rfl
  have base : sha outside w = joinFirst rem (roleDST r) (roleTable w r) := by
    simpa only [original] using fill_sha fits outside w r (roleTable w r)
  have hseed : sha outside w (b0Key msg (roleDST r)) = seed := by
    rw [base]
    simp only [joinFirst,readFirst_b0,seed,rem]
  rw [fill_sha fits outside w r _,join_update,← base]
  simp only [firstAddress,hseed]

/-- A successful finite link or separate-PA search uses the same raw B1 address
when evaluated on its returned replay. The post-replay binding digest may differ. -/
theorem role_partner_site {C : Type} {limbs reps U : Nat} (fits : limbs*reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (F : World limbs reps → C)
    (score : C → Bool) (root : C → BindingDigest) (w : World limbs reps) (r : Option SMRound)
    (xs : Fin U → BindingDigest) (word : BindingDigest)
    (found : firstPassing (roleTest outside F score root w r) xs = some word) :
    let msg := fun v => roleInput r (root (F v))
    let rem := roleRemainder outside w r
    let seed := rem (b0Key (msg w) (roleDST r))
    let changed := fillRole w r (Function.update (roleTable w r) seed word)
    firstAddress (sha outside w) (msg w) (roleDST r) =
      firstAddress (sha outside changed) (msg changed) (roleDST r) := by
  intro msg rem seed changed
  have same := (role_partner_witness fits outside F score root w r xs word found).2.1
  have slot (t : SeedTable) (m : ByteArray) :
      firstAddress (sha outside (fillRole w r t)) m (roleDST r) =
        blockKey (rem (b0Key m (roleDST r))).val 1 (roleDST r) := by
    simp [fill_sha fits,firstAddress,joinFirst,readFirst_b0,rem]
  have orig : fillRole w r (roleTable w r) = w := by cases r <;> rfl
  have left := slot (roleTable w r) (msg w)
  rw [orig] at left
  exact left.trans ((congrArg (fun d : BindingDigest => blockKey d.val 1 (roleDST r)) same.symm).trans
    (slot _ (msg changed)).symm)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
