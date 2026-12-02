-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ChallengeBridge
import DeviceBinding.ChallengeSlot

/-! # Common ideal challenge answers for the four-slot layout

The core, date and pseudonym interfaces reduce a raw 48-byte XMD word modulo
the BLS12-381 scalar order. The device interface retains its root and typed
words. At a fresh address the common oracle samples both components, so that
each interface can discard its unused coordinate. The BLS12-381 projection
includes the modulo bias of the native scalar view.

The compact FS adapters below require proof decorations carrying the unused
coordinate, and the raw XMD word for a proof that carries only a scalar. The
equality statements concern a single decorated verification. Relating full
adversarial games requires an oracle simulation supplying these decorations
at the correct addresses, with query accounting. The device component uses
one fixed transfer configuration and profile.
-/

open OracleComp OracleSpec

namespace DeviceBinding

set_option exponentiation.threshold 1024

/-- The order used by the Annex A.6.2.2 `hash_to_scalar` function. -/
def bbsScalarOrder : Nat :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- The native scalar view of a raw ideal XMD word. -/
def bbsScalarView (word : FieldWord) : Nat := word.val % bbsScalarOrder

abbrev DeviceAnswer (p : Profile) (limbs reps bits : Nat) :=
  BindingDigest × ChallengeWords p limbs reps bits

/-- One compact challenge type shared by the three scalar slots and the device slot. -/
abbrev MixedChallenge (p : Profile) (limbs reps bits : Nat) :=
  FieldWord × DeviceAnswer p limbs reps bits

/-- A common challenge projects to the native XMD output followed by scalar reduction. -/
theorem mixedScalar_uniform_raw (p : Profile) (limbs reps bits : Nat) :
    (bbsScalarView ∘ (Prod.fst : MixedChallenge p limbs reps bits → FieldWord)) <$>
        ($ᵗ (MixedChallenge p limbs reps bits)) =ᵈ bbsScalarView <$> ($ᵗ FieldWord) := by
  have h := (uniform_projection_of_equiv (Equiv.refl (MixedChallenge p limbs reps bits))).map
    bbsScalarView
  rw [Functor.map_map] at h
  exact h

/-- The device projection of a common challenge is a uniform typed device answer. -/
theorem mixedDevice_uniform (p : Profile) (limbs reps bits : Nat) :
    (Prod.snd : MixedChallenge p limbs reps bits → DeviceAnswer p limbs reps bits) <$>
        ($ᵗ (MixedChallenge p limbs reps bits)) =ᵈ ($ᵗ (DeviceAnswer p limbs reps bits)) :=
  uniform_projection_of_equiv (Equiv.prodComm _ _)

/-- Pull a native compatibility predicate back across a finite padding component. -/
def paddedPairSlot {A B Padding : Type} [Fintype Padding] (e : A ≃ B × Padding)
    (slot : Socket.PairSlot B) : Socket.PairSlot A where
  compat a a' := slot.compat (e a).1 (e a').1
  ell := slot.ell * Fintype.card Padding

private theorem paddedFilter_card {A B Padding : Type} [Fintype A] [Fintype B] [Fintype Padding]
    (e : A ≃ B × Padding) (q : B → Prop) [DecidablePred q] :
    (Finset.univ.filter fun a => q (e a).1).card =
      (Finset.univ.filter q).card * Fintype.card Padding := by
  let e' : {a : A // q (e a).1} ≃ {b : B // q b} × Padding :=
    { toFun := fun a => (⟨(e a.val).1, a.property⟩, (e a.val).2)
      invFun := fun b => ⟨e.symm (b.1.val, b.2), by rw [e.apply_symm_apply]; exact b.1.property⟩
      left_inv := by intro a; apply Subtype.ext; exact e.symm_apply_apply _
      right_inv := by
        intro b
        have h := e.apply_symm_apply (b.1.val, b.2)
        apply Prod.ext
        · apply Subtype.ext
          change (e (e.symm (b.1.val, b.2))).1 = b.1.val
          exact congrArg Prod.fst h
        · change (e (e.symm (b.1.val, b.2))).2 = b.2
          exact congrArg Prod.snd h }
  rw [← Fintype.card_subtype, Fintype.card_congr e', Fintype.card_prod, Fintype.card_subtype]

theorem paddedPairSlot_bound {A B Padding : Type} [Fintype A] [Fintype B] [Fintype Padding]
    (e : A ≃ B × Padding) (slot : Socket.PairSlot B) (h : slot.Bound) :
    (paddedPairSlot e slot).Bound := by
  intro a
  refine ⟨(h (e a).1).1, ?_⟩
  change (Finset.univ.filter fun a' => slot.compat (e a).1 (e a').1 = false).card ≤ _
  rw [paddedFilter_card e (fun b => slot.compat (e a).1 b = false)]
  exact Nat.mul_le_mul_right _ (h (e a).1).2

/-- The common slot for the three scalar-backed compact proofs. -/
def mixedScalarSlot (p : Profile) (limbs reps bits : Nat) :
    Socket.PairSlot (MixedChallenge p limbs reps bits) :=
  paddedPairSlot (Equiv.refl _)
    (Socket.slot1 bbsScalarView (wordModulusFibreCeiling bbsScalarOrder))

theorem mixedScalarSlot_bound (p : Profile) (limbs reps bits : Nat) :
    (mixedScalarSlot p limbs reps bits).Bound := by
  unfold mixedScalarSlot
  apply paddedPairSlot_bound
  intro c
  constructor
  · simp [Socket.slot1]
  · change (Finset.univ.filter fun w : FieldWord =>
      decide (bbsScalarView c ≠ bbsScalarView w) = false).card ≤ _
    simp only [decide_eq_false_iff_not, not_not]
    change (Finset.univ.filter fun w : FieldWord =>
      c.val % bbsScalarOrder = w.val % bbsScalarOrder).card ≤ wordModulusFibreCeiling bbsScalarOrder
    simpa only [eq_comm] using wordModulo_fibre_le bbsScalarOrder c

/-- The device slot on the same common answer type. -/
noncomputable def mixedDeviceSlot (p : Profile) (limbs reps bits : Nat) :
    Socket.PairSlot (MixedChallenge p limbs reps bits) :=
  paddedPairSlot (Equiv.prodComm _ _) (deviceDerivedSlot p limbs reps bits).toPair

theorem mixedDeviceSlot_bound (p : Profile) (limbs reps bits : Nat) :
    (mixedDeviceSlot p limbs reps bits).Bound :=
  paddedPairSlot_bound _ _ (deviceDerivedSlot_bound p limbs reps bits)

/-- Re-express a native compact FS verifier on a padded answer type. -/
def compactFSWithPadding {A Native Padding Stmt Proof Commit : Type}
    (e : A ≃ Native × Padding) (fs : Star.CompactFS Stmt Proof Commit Native) :
    Star.CompactFS Stmt (Proof × Padding) Commit A where
  checks s π := fs.checks s π.1
  firstMsg s π := fs.firstMsg s π.1
  chal s π := e.symm (fs.chal s π.1, π.2)

/-- Decorating the native proof with the answer's unused component preserves acceptance. -/
theorem compactFSWithPadding_accepts {A Native Padding Stmt Proof Commit : Type}
    [DecidableEq A] [DecidableEq Native]
    (e : A ≃ Native × Padding) (fs : Star.CompactFS Stmt Proof Commit Native)
    (s : Stmt) (π : Proof) (a : A) :
    (compactFSWithPadding e fs).accepts s (π, (e a).2) a = fs.accepts s π (e a).1 := by
  have he : e.symm (fs.chal s π, (e a).2) = a ↔ fs.chal s π = (e a).1 := by
    constructor
    · intro h
      rw [← h, e.apply_symm_apply]
    · intro h
      rw [h, Prod.mk.eta, e.symm_apply_apply]
  simp only [Star.CompactFS.accepts, compactFSWithPadding]
  exact congrArg (fun b => fs.checks s π && b) (decide_eq_decide.mpr he)

/-- Padded compatible transcript pairs give native compatible transcript pairs. -/
theorem compactFSWithPadding_compatPair {A Native Padding Stmt Proof Commit : Type}
    [Fintype Native] [Fintype Padding]
    (e : A ≃ Native × Padding) (fs : Star.CompactFS Stmt Proof Commit Native)
    (slot : Socket.PairSlot Native) (hslot : slot.Bound)
    (s : Stmt) (π₁ π₂ : Proof × Padding)
    (h : Socket.CompatPair (compactFSWithPadding e fs) (paddedPairSlot e slot) s π₁ π₂) :
    Socket.CompatPair fs slot s π₁.1 π₂.1 := by
  obtain ⟨⟨hc₁, hc₂, hfirst, _⟩, hcompat⟩ := h
  simp only [paddedPairSlot, compactFSWithPadding, Equiv.apply_symm_apply] at hcompat
  refine ⟨⟨hc₁, hc₂, hfirst, ?_⟩, hcompat⟩
  intro heq
  rw [heq, (hslot _).1] at hcompat
  contradiction

/-- Add a raw XMD preimage to a compact proof whose challenge is a scalar. -/
def compactScalarWordFS {Stmt Proof Commit : Type} (fs : Star.CompactFS Stmt Proof Commit Nat) :
    Star.CompactFS Stmt (Proof × FieldWord) Commit FieldWord where
  checks s π := fs.checks s π.1 && decide (fs.chal s π.1 = bbsScalarView π.2)
  firstMsg s π := fs.firstMsg s π.1
  chal _ π := π.2

/-- The added preimage check preserves native acceptance at a supplied XMD word. -/
theorem compactScalarWordFS_accepts {Stmt Proof Commit : Type}
    (fs : Star.CompactFS Stmt Proof Commit Nat) (s : Stmt) (π : Proof) (w : FieldWord) :
    (compactScalarWordFS fs).accepts s (π, w) w = fs.accepts s π (bbsScalarView w) := by
  simp [Star.CompactFS.accepts, compactScalarWordFS]

/-- Compatibility in the raw-word slot guarantees different native scalar challenges. -/
theorem compactScalarWordFS_transcriptPair {Stmt Proof Commit : Type}
    (fs : Star.CompactFS Stmt Proof Commit Nat) (s : Stmt) (π₁ π₂ : Proof × FieldWord)
    (h : Socket.CompatPair (compactScalarWordFS fs)
      (Socket.slot1 bbsScalarView (wordModulusFibreCeiling bbsScalarOrder)) s π₁ π₂) :
    fs.TranscriptPair s π₁.1 π₂.1 := by
  obtain ⟨⟨hc₁, hc₂, hfirst, _⟩, hcompat⟩ := h
  simp only [compactScalarWordFS, Bool.and_eq_true, decide_eq_true_eq] at hc₁ hc₂
  simp only [compactScalarWordFS, Socket.slot1, decide_eq_true_eq] at hcompat
  exact ⟨hc₁.1, hc₂.1, hfirst, fun heq => hcompat (hc₁.2.symm.trans (heq.trans hc₂.2))⟩

/-- Compact verification for any of the three scalar slots after decorating its proof. -/
theorem mixedScalar_accepts {Stmt Proof Commit : Type}
    {p : Profile} {limbs reps bits : Nat} [DecidableEq (MixedChallenge p limbs reps bits)]
    (fs : Star.CompactFS Stmt Proof Commit Nat) (s : Stmt) (π : Proof)
    (a : MixedChallenge p limbs reps bits) :
    (compactFSWithPadding (Equiv.refl _) (compactScalarWordFS fs)).accepts
      s ((π, a.1), a.2) a = fs.accepts s π (bbsScalarView a.1) := by
  have h := compactFSWithPadding_accepts (Equiv.refl (MixedChallenge p limbs reps bits))
    (compactScalarWordFS fs) s (π, a.1) a
  exact h.trans (compactScalarWordFS_accepts fs s π a.1)

/-- Compact device verification after decorating its proof with the scalar padding. -/
theorem mixedDevice_accepts {Stmt Proof Commit : Type}
    {p : Profile} {limbs reps bits : Nat} [DecidableEq (MixedChallenge p limbs reps bits)]
    [DecidableEq (DeviceAnswer p limbs reps bits)]
    (fs : Star.CompactFS Stmt Proof Commit (DeviceAnswer p limbs reps bits))
    (s : Stmt) (π : Proof) (a : MixedChallenge p limbs reps bits) :
    (compactFSWithPadding (Equiv.prodComm _ _) fs).accepts
      s (π, a.1) a = fs.accepts s π a.2 :=
  compactFSWithPadding_accepts (Equiv.prodComm _ _) fs s π a

end DeviceBinding
