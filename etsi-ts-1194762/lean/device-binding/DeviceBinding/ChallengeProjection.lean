-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ChallengeBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The finite projection of ideal device derivations

The ideal oracle provides one independent uniform 384-bit word at each
fresh typed address. Transfer uses the high `b_c` bits, viewed as the
prefix of a 256-bit reply. SM_BITS uses one 128-bit block, ordered with
round `i` as bit `i` of the little-endian representative. The three
hash-to-field roles retain the complete 48-byte word. The shared-bit
profile discards the reserved PA words and reuses the SM bits.

The padding equivalence is a finite statement about this ideal experiment.
A reduction from the concrete SHA-256, SHAKE256 and XMD calls is separate.
-/

namespace DeviceBinding

set_option exponentiation.threshold 1024

/-- One address for each transfer entry, on-curve, link, SM_BITS block and PA round. -/
abbrev DeviceDerivationAddress (limbs reps : Nat) :=
  (Fin limbs × Fin reps) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ SMRound

abbrev RawDeviceDerivations (limbs reps : Nat) :=
  DeviceDerivationAddress limbs reps → FieldWord

def transferDerivationIndex {limbs reps : Nat} (j : Fin limbs) (t : Fin reps) :
    Fin (limbs * reps) :=
  finProdFinEquiv (j, t)

theorem transferDerivationIndex_val {limbs reps : Nat} (j : Fin limbs) (t : Fin reps) :
    (transferDerivationIndex j t).val = j.val * reps + t.val := by
  change t.val + reps * j.val = j.val * reps + t.val
  ac_rfl

/-- Split a 384-bit word at a specified prefix length. -/
def splitRawWord (kept : Nat) (h : kept ≤ 384) :
    FieldWord ≃ Fin (2 ^ kept) × Fin (2 ^ (384 - kept)) :=
  (finCongr (show 2 ^ 384 = 2 ^ kept * 2 ^ (384 - kept) by
    rw [← Nat.pow_add, Nat.add_sub_of_le h])).trans finProdFinEquiv.symm

set_option maxRecDepth 1024 in
theorem splitRawWord_prefix_val (kept : Nat) (h : kept ≤ 384) (w : FieldWord) :
    ((splitRawWord kept h w).1).val = w.val / 2 ^ (384 - kept) := rfl

/-- Viewing the high 256 bits as a SHA-256 reply gives the same transfer prefix. -/
theorem splitRawWord_transfer_prefix (b_c : Nat) (h : b_c ≤ 256) (w : FieldWord) :
    ((splitRawWord b_c (by omega) w).1).val = (w.val / 2 ^ 128) / 2 ^ (256 - b_c) := by
  rw [splitRawWord_prefix_val, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 2
  omega

private def boolFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun n := n.val = 1
  left_inv := by intro b; cases b <;> rfl
  right_inv := by
    intro n
    apply Fin.ext
    have hn := n.isLt
    by_cases h : n.val = 1 <;> simp [h]
    omega

/-- The order here is round 0 in the low bit, then ascending rounds. -/
private def smWordEquiv : Fin (2 ^ 128) ≃ (SMRound → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => boolFinTwo.symm)

def PADiscarded : Profile → Type
  | .sharedBit => SMRound → FieldWord
  | .separatePA => Unit

instance (p : Profile) : Fintype (PADiscarded p) := by
  cases p <;> unfold PADiscarded <;> infer_instance

private def splitPA (p : Profile) : (SMRound → FieldWord) ≃ PAWords p × PADiscarded p := by
  cases p
  · exact
      { toFun := fun f => ((), f)
        invFun := fun x => x.2
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨⟨⟩, f⟩; rfl }
  · exact
      { toFun := fun f => (f, ())
        invFun := fun x => x.1
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨f, ⟨⟩⟩; rfl }

/-- Bits discarded from the transfer and SM prefixes, and the unused shared-bit PA words. -/
abbrev DiscardedDeviceBits (p : Profile) (limbs reps b_c : Nat) :=
  (Fin limbs → Fin reps → Fin (2 ^ (384 - b_c))) × Fin (2 ^ 256) × PADiscarded p

private def smSplit :
    FieldWord ≃ (SMRound → Bool) × Fin (2 ^ 256) :=
  (splitRawWord 128 (by decide)).trans (Equiv.prodCongr smWordEquiv (Equiv.refl _))

set_option maxRecDepth 1024 in
/-- The SM word is interpreted with round zero as the least significant bit. -/
theorem smSplit_bit (w : FieldWord) (i : SMRound) :
    (smSplit w).1 i = decide (w.val / 2 ^ 256 / 2 ^ i.val % 2 = 1) := by
  have h := splitRawWord_prefix_val 128 (by decide) w
  change decide (((splitRawWord 128 (by decide) w).1).val / 2 ^ i.val % 2 = 1) = _
  rw [h]

/-- The typed projection and the exact complementary padding of a raw ideal table. -/
def deviceDerivationEquiv (p : Profile) (limbs reps b_c : Nat) (h : b_c ≤ 384) :
    RawDeviceDerivations limbs reps ≃
      ChallengeWords p limbs reps b_c × DiscardedDeviceBits p limbs reps b_c where
  toFun raw :=
    (⟨fun j t => (splitRawWord b_c h (raw (.inl (j, t)))).1,
      raw (.inr (.inl ())), raw (.inr (.inr (.inl ()))),
      (smSplit (raw (.inr (.inr (.inr (.inl ())))))).1,
      (splitPA p (fun i => raw (.inr (.inr (.inr (.inr i)))))).1⟩,
      (fun j t => (splitRawWord b_c h (raw (.inl (j, t)))).2),
      (smSplit (raw (.inr (.inr (.inr (.inl ())))))).2,
      (splitPA p (fun i => raw (.inr (.inr (.inr (.inr i)))))).2)
  invFun x
    | .inl (j, t) => (splitRawWord b_c h).symm (x.1.transfer j t, x.2.1 j t)
    | .inr (.inl ()) => x.1.onCurve
    | .inr (.inr (.inl ())) => x.1.link
    | .inr (.inr (.inr (.inl ()))) => smSplit.symm (x.1.smBit, x.2.2.1)
    | .inr (.inr (.inr (.inr i))) => (splitPA p).symm (x.1.pa, x.2.2.2) i
  left_inv raw := by
    funext a
    rcases a with ⟨j, t⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | i
    · exact (splitRawWord b_c h).symm_apply_apply _
    · rfl
    · rfl
    · exact smSplit.symm_apply_apply _
    · exact congrFun ((splitPA p).symm_apply_apply (fun i =>
        raw (.inr (.inr (.inr (.inr i)))))) i
  right_inv x := by
    rcases x with ⟨⟨tr, oc, lk, sm, pa⟩, transferPadding, smPadding, paPadding⟩
    have htr : ∀ j t, splitRawWord b_c h ((splitRawWord b_c h).symm
        (tr j t, transferPadding j t)) = (tr j t, transferPadding j t) :=
      fun j t => (splitRawWord b_c h).apply_symm_apply _
    have hsm := smSplit.apply_symm_apply (sm, smPadding)
    have hpa := (splitPA p).apply_symm_apply (pa, paPadding)
    simp only [htr, hsm, hpa]

/-- Every typed challenge has the same number of raw tables above it. -/
theorem deviceDerivation_fibre_card (p : Profile) (limbs reps b_c : Nat) (h : b_c ≤ 384)
    (centre : ChallengeWords p limbs reps b_c) :
    letI : DecidablePred (fun raw : RawDeviceDerivations limbs reps =>
        (deviceDerivationEquiv p limbs reps b_c h raw).1 = centre) := Classical.decPred _
    (Finset.univ.filter fun raw : RawDeviceDerivations limbs reps =>
        (deviceDerivationEquiv p limbs reps b_c h raw).1 = centre).card =
      Fintype.card (DiscardedDeviceBits p limbs reps b_c) := by
  classical
  let e := deviceDerivationEquiv p limbs reps b_c h
  let fibre : { raw : RawDeviceDerivations limbs reps // (e raw).1 = centre } ≃
      DiscardedDeviceBits p limbs reps b_c :=
    { toFun := fun raw => (e raw.val).2
      invFun := fun pad => ⟨e.symm (centre, pad), by simp⟩
      left_inv := by
        intro raw
        apply Subtype.ext
        apply e.injective
        rw [e.apply_symm_apply]
        exact Prod.ext raw.property.symm rfl
      right_inv := fun pad => congrArg Prod.snd (e.apply_symm_apply (centre, pad)) }
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr fibre

end DeviceBinding
