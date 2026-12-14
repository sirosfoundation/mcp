-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9DevicePrefixes

/-! # Count incompatible root substitutions by the registered challenge fibres

All projections are functions of one replacement digest. No independence
between challenges on the public table is used in this deterministic step.
-/

namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour

open SharedShaXmd ShakeFork
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

/-- A bound on every output fibre, allowing the centre to depend on the table. -/
def DeviceFibres {α : Type} [DecidableEq α] (f : BindingDigest → α) (B : ℕ) : Prop :=
  ∀ y, (Finset.univ.filter fun d => f d = y).card ≤ B

def deviceCutoff (p : Profile) (limbs Bsm Bt Bf : ℕ) : ℕ :=
  Bsm + limbs * Bt + (2 + (if p = .separatePA then 128 else 0)) * Bf

private theorem each_card {n b : ℕ} (f : Fin n → Finset BindingDigest)
    (bound : ∀ i, (f i).card ≤ b) :
    (Finset.univ.biUnion f).card ≤ n * b := by
  refine Finset.card_biUnion_le.trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)).trans_eq (by simp)

/-- If no round forks but the SM bit string changes, the PA field must
collide at a round where the bit changed. The shared-bit case is impossible. -/
theorem pa_collision_at_changed_bit {p : Profile} {limbs reps bits : ℕ}
    (c c' : ChallengeWords p limbs reps bits)
    (noFork : ¬ SMFork c c') (change : c.smBit ≠ c'.smBit) :
    p = .separatePA ∧ ∃ i, c.smBit i ≠ c'.smBit i ∧ paChallenge c' i = paChallenge c i := by
  have separate : p = .separatePA := by
    cases p with
    | sharedBit => exact (noFork ((sharedBit_smFork_iff _ _).mpr change)).elim
    | separatePA => rfl
  obtain ⟨i,diff⟩ : ∃ i, c.smBit i ≠ c'.smBit i := by
    by_contra! h
    exact change (funext h)
  exact ⟨separate, i, diff, by_contra fun neq => noFork ⟨i,diff,Ne.symm neq⟩⟩

/-- Union bound on the actual native predicate. Every replacement uses
`substitute H x.key w` throughout and every limb comparison is of the
entire tuple of high bits in repetition order. -/
theorem badRoots_le_of_substitute
    (cfg : DeviceConfig) (fits : cfg.bits ≤ 256) (H : PublicSHA) (x : DeviceFrame)
    (Bsm Bt Bf : ℕ)
    (sm : DeviceFibres (smPrefixes cfg.shake) Bsm)
    (tr : ∀ j, DeviceFibres (transferPrefixes cfg fits H j) Bt)
    (oc : DeviceFibres (fun w => fieldChallenge (reply cfg (substitute H x.key w) x.key).onCurve) Bf)
    (lk : DeviceFibres (fun w => fieldChallenge (reply cfg (substitute H x.key w) x.key).link) Bf)
    (pa : cfg.profile = .separatePA → ∀ i,
      DeviceFibres (fun w => paChallenge (reply cfg (substitute H x.key w) x.key) i) Bf) :
    badRoots cfg H x.key ≤ deviceCutoff cfg.profile cfg.limbs Bsm Bt Bf := by
  let c := reply cfg H x.key
  let next := fun w => reply cfg (substitute H x.key w) x.key
  let ocSet := Finset.univ.filter fun w => fieldChallenge (next w).onCurve = fieldChallenge c.onCurve
  let lkSet := Finset.univ.filter fun w => fieldChallenge (next w).link = fieldChallenge c.link
  let smSet := Finset.univ.filter fun w => smPrefixes cfg.shake w = smPrefixes cfg.shake (fixedRoot H x.key)
  let trRow := fun j => Finset.univ.filter fun w => transferPrefixes cfg fits H j w = c.transfer j
  let paRow := fun i => Finset.univ.filter fun w => paChallenge (next w) i = paChallenge c i
  let trSet := Finset.univ.biUnion trRow
  let paSet := if cfg.profile = .separatePA then Finset.univ.biUnion paRow else ∅
  have covered : (Finset.univ.filter fun w => goodRoot cfg H x.key w = false) ⊆
      (smSet ∪ trSet) ∪ ((ocSet ∪ lkSet) ∪ paSet) := by
    intro w hw
    have failed : ¬ Compatible c (next w) := of_decide_eq_false (Finset.mem_filter.mp hw).2
    by_cases o : fieldChallenge (next w).onCurve = fieldChallenge c.onCurve
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,o⟩)))
    by_cases l : fieldChallenge (next w).link = fieldChallenge c.link
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩)))
    by_cases t : TransferForks c (next w)
    · have failedSM : ¬ SMFork c (next w) := fun fork => failed ⟨Ne.symm o, Ne.symm l, t, fork⟩
      by_cases same : c.smBit = (next w).smBit
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩))
        apply ShakeProjection.bitsEquiv.injective
        exact (substitute_smBit cfg H x w).symm.trans (same.symm.trans (reply_smBit cfg H x.key))
      · obtain ⟨sep,i,_,collision⟩ := pa_collision_at_changed_bit c (next w) failedSM same
        refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        rw [show paSet = Finset.univ.biUnion paRow from ite_eq_left sep]
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,collision⟩⟩
    · obtain ⟨j,hj⟩ := not_forall.mp t
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩))
      rw [← substitute_transferPrefixes cfg fits H x j w]
      exact funext fun i => by_contra fun neq => hj ⟨i, Ne.symm neq⟩
  have trSize : trSet.card ≤ cfg.limbs * Bt := each_card trRow (fun j => tr j _)
  have paSize : paSet.card ≤ (if cfg.profile = .separatePA then 128 else 0) * Bf := by
    by_cases sep : cfg.profile = .separatePA
    · rw [show paSet = Finset.univ.biUnion paRow from ite_eq_left sep, ite_eq_left sep]
      exact each_card paRow (fun i => pa sep i _)
    · simp [paSet, sep]
  refine (Finset.card_le_card covered).trans ((Finset.card_union_le _ _).trans ?_)
  unfold deviceCutoff
  rw [Nat.add_mul, Nat.two_mul]
  exact Nat.add_le_add
    ((Finset.card_union_le smSet trSet).trans (Nat.add_le_add (sm _) trSize))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le ocSet lkSet).trans (Nat.add_le_add (oc _) (lk _))) paSize))

/-- Actual reduced output at the registered on-curve, link or indexed PA
target. The XMD computation includes both output blocks on the same table. -/
def deviceRoleValue (H : PublicSHA) (role : FieldRole) (d : BindingDigest) : ℕ :=
  fieldChallenge (toFieldWord (fixedExpand H (role.target d).2 (role.target d).1))

def DeviceFieldFibres (p : Profile) (H : PublicSHA) (Bf : ℕ) : Prop :=
  DeviceFibres (deviceRoleValue H .onCurve) Bf ∧
  DeviceFibres (deviceRoleValue H .link) Bf ∧
  (p = .separatePA → ∀ i, DeviceFibres (deviceRoleValue H (.pa i)) Bf)

private theorem substitute_onCurve (cfg : DeviceConfig) (H : PublicSHA) (x : DeviceFrame)
    (w : BindingDigest) :
    fieldChallenge (reply cfg (substitute H x.key w) x.key).onCurve =
      deviceRoleValue (substitute H x.key w) .onCurve w := by
  unfold reply fixedDeviceAnswer
  rw [substitute_root]
  rfl

private theorem substitute_link (cfg : DeviceConfig) (H : PublicSHA) (x : DeviceFrame)
    (w : BindingDigest) :
    fieldChallenge (reply cfg (substitute H x.key w) x.key).link =
      deviceRoleValue (substitute H x.key w) .link w := by
  unfold reply fixedDeviceAnswer
  rw [substitute_root]
  rfl

private theorem substitute_pa (cfg : DeviceConfig) (H : PublicSHA) (x : DeviceFrame)
    (sep : cfg.profile = .separatePA) (i : SMRound) (w : BindingDigest) :
    paChallenge (reply cfg (substitute H x.key w) x.key) i =
      deviceRoleValue (substitute H x.key w) (.pa i) w := by
  unfold reply fixedDeviceAnswer
  rw [substitute_root, sep]
  rfl

/-- The field preservation argument can be applied to a fixed reference
table. In particular it can recover the outside SHA after both the scalar
and binding coordinates have been filled. -/
theorem badRoots_le_of_roles (cfg : DeviceConfig) (fits : cfg.bits ≤ 256)
    (H F : PublicSHA) (x : DeviceFrame) (Bsm Bt Bf : ℕ)
    (sm : DeviceFibres (smPrefixes cfg.shake) Bsm)
    (tr : ∀ j, DeviceFibres (transferPrefixes cfg fits H j) Bt)
    (fields : DeviceFieldFibres cfg.profile F Bf)
    (kept : ∀ r d, deviceRoleValue (substitute H x.key d) r d = deviceRoleValue F r d) :
    badRoots cfg H x.key ≤ deviceCutoff cfg.profile cfg.limbs Bsm Bt Bf := by
  refine badRoots_le_of_substitute cfg fits H x Bsm Bt Bf sm tr ?_ ?_ ?_
  · simp only [substitute_onCurve, kept]
    exact fields.1
  · simp only [substitute_link, kept]
    exact fields.2.1
  · intro sep i
    simp only [substitute_pa cfg H x sep, kept]
    exact fields.2.2 sep i

/-- Pointwise composition on a single SHA table. -/
theorem badRoots_le (cfg : DeviceConfig) (fits : cfg.bits ≤ 256)
    (H : PublicSHA) (x : DeviceFrame) (Bsm Bt Bf : ℕ)
    (sm : DeviceFibres (smPrefixes cfg.shake) Bsm)
    (tr : ∀ j, DeviceFibres (transferPrefixes cfg fits H j) Bt)
    (fields : DeviceFieldFibres cfg.profile H Bf)
    (kept : ∀ r d, deviceRoleValue (substitute H x.key d) r d = deviceRoleValue H r d) :
    badRoots cfg H x.key ≤ deviceCutoff cfg.profile cfg.limbs Bsm Bt Bf :=
  badRoots_le_of_roles cfg fits H H x Bsm Bt Bf sm tr fields kept

/-- All three occupancy bounds may be checked on the same outside SHA and
registered SHAKE prefix table, before the retained output chooses a frame.
The comparison itself still reads the actual full table at that output. -/
theorem not_heavy_of_roles {b n : ℕ} {A : Type} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (outside : PublicSHA) (dev : A → DeviceFrame) (cfg : DeviceConfig) (fits : cfg.bits ≤ 256)
    (Bsm Bt Bf : ℕ) (sm : DeviceFibres (smPrefixes cfg.shake) Bsm)
    (tr : ∀ j, DeviceFibres (transferPrefixes cfg fits outside j) Bt)
    (fields : DeviceFieldFibres cfg.profile outside Bf)
    (z : Response n A)
    (kept : ∀ r d,
      deviceRoleValue (substitute (sha C number outside z.1.1) (dev z.1.2.1).key d) r d =
        deviceRoleValue outside r d) :
    ¬ Heavy C number outside dev cfg (deviceCutoff cfg.profile cfg.limbs Bsm Bt Bf) z := by
  apply Nat.not_lt_of_ge
  refine badRoots_le_of_roles cfg fits _ outside _ Bsm Bt Bf sm ?_ fields kept
  intro j
  rw [transferPrefixes_sha]
  exact tr j

theorem not_heavy_joined {b n : ℕ} {A : Type} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (outside : PublicSHA) (dev : A → DeviceFrame) (cfg : DeviceConfig) (fits : cfg.bits ≤ 256)
    (G : PublicShake) (words : DigestWords) (Bsm Bt Bf : ℕ) (sm : DeviceFibres words Bsm)
    (tr : ∀ j, DeviceFibres (transferPrefixes cfg fits outside j) Bt)
    (fields : DeviceFieldFibres cfg.profile outside Bf)
    (z : Response n A)
    (kept : ∀ r d,
      deviceRoleValue (substitute (sha C number outside z.1.1) (dev z.1.2.1).key d) r d =
        deviceRoleValue outside r d) :
    ¬ Heavy C number outside dev {cfg with shake := joinedShake G words}
      (deviceCutoff cfg.profile cfg.limbs Bsm Bt Bf) z := by
  refine not_heavy_of_roles C number outside dev {cfg with shake := joinedShake G words}
    fits Bsm Bt Bf ?_ tr fields z kept
  change DeviceFibres (smPrefixes (joinedShake G words)) Bsm
  rw [smPrefixes_joined]
  exact sm

/-- Event form of the deterministic estimate. The witness is a large fibre
of one registered role for the whole root set. No union over the selected
credential, root coordinate or output is necessary. -/
theorem heavy_large_fibre {b n : ℕ} {A : Type} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (outside : PublicSHA) (dev : A → DeviceFrame) (cfg : DeviceConfig) (fits : cfg.bits ≤ 256)
    (Bsm Bt Bf cut : ℕ) (large : deviceCutoff cfg.profile cfg.limbs Bsm Bt Bf ≤ cut)
    (z : Response n A)
    (kept : ∀ r d,
      deviceRoleValue (substitute (sha C number outside z.1.1) (dev z.1.2.1).key d) r d =
        deviceRoleValue outside r d)
    (heavy : Heavy C number outside dev cfg cut z) :
    ¬ DeviceFibres (smPrefixes cfg.shake) Bsm ∨
    (∃ j, ¬ DeviceFibres (transferPrefixes cfg fits outside j) Bt) ∨
    ¬ DeviceFibres (deviceRoleValue outside .onCurve) Bf ∨
    ¬ DeviceFibres (deviceRoleValue outside .link) Bf ∨
    (cfg.profile = .separatePA ∧ ∃ i, ¬ DeviceFibres (deviceRoleValue outside (.pa i)) Bf) := by
  by_contra fail
  push Not at fail
  exact not_heavy_of_roles C number outside dev cfg fits Bsm Bt Bf fail.1 fail.2.1
    ⟨fail.2.2.1,fail.2.2.2.1,fail.2.2.2.2⟩ z kept (lt_of_le_of_lt large heavy)

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour
