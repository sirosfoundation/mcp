-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaShakeProjection
import DeviceBinding.SharedShaDirectReader

/-! # What two passes at the same scalar-multiplication bit address share

A SHAKE address identifies a binding digest. This theorem takes the additional
step back to the device message and first-message bytes. It returns an explicit
collision on one of the two pairs of SHA-256 inputs if the anchor differs.
It applies to the actual registered observer for a fixed raw SHA function.
-/
namespace DeviceBinding.SharedShaReplay.ShakeFork
open Socket CanonicalFourSlot SharedShaXmd

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- Exact outer SHA input built from the parsed first message. -/
def outerInput (shaFn : ByteArray → BindingDigest) (parsed : ParsedBindingTail pg v) (out : Out) :=
  bindingAddress (shaFn (innerMessage pg v out)) (BindingTail.toBytes limbs cfg.reps (parsed.tail out))

def collideAt (shaFn : ByteArray → BindingDigest) (x y : ByteArray) : Prop :=
  x ≠ y ∧ shaFn x = shaFn y

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem sameRoot_anchor_or_collision (shaFn : ByteArray → BindingDigest)
    (parsed : ParsedBindingTail pg v) (a b : Out)
    (roots : shaFn (outerInput pg v shaFn parsed a) = shaFn (outerInput pg v shaFn parsed b)) :
    (v.device.statement a = v.device.statement b ∧ v.device.first a = v.device.first b) ∨
      collideAt shaFn (innerMessage pg v a) (innerMessage pg v b) ∨
      collideAt shaFn (outerInput pg v shaFn parsed a) (outerInput pg v shaFn parsed b) := by
  by_cases outerEq : outerInput pg v shaFn parsed a = outerInput pg v shaFn parsed b
  · have decoded := congrArg (readBinding limbs cfg.reps) outerEq
    have readOne (o : Out) : readBinding limbs cfg.reps (outerInput pg v shaFn parsed o) =
        some (shaFn (innerMessage pg v o), parsed.tail o) := (readBinding_spec _ _ _).mpr rfl
    rw [readOne, readOne] at decoded
    have parts := Option.some.inj decoded
    have innerEq := congrArg Prod.fst parts
    have tailEq := congrArg Prod.snd parts
    by_cases msgEq : innerMessage pg v a = innerMessage pg v b
    · left
      apply v.codec.hashIn_inj
      rw [← innerLogicalKey pg v parsed a, ← innerLogicalKey pg v parsed b, msgEq]
      exact congrArg (fun t => (innerMessage pg v b, BindingTail.toBytes limbs cfg.reps t)) tailEq
    · exact Or.inr (Or.inl ⟨msgEq, innerEq⟩)
  · exact Or.inr (Or.inr ⟨outerEq, roots⟩)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem sameBitAddress_anchor_or_collision (shaFn : ByteArray → BindingDigest)
    (leftShake rightShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v) (a b : Out)
    (same : ShakeProjection.address (fixedObservation (profile := profile) pg v shaFn leftShake parsed a).binding =
      ShakeProjection.address (fixedObservation (profile := profile) pg v shaFn rightShake parsed b).binding) :
    (v.device.statement a = v.device.statement b ∧ v.device.first a = v.device.first b) ∨
      collideAt shaFn (innerMessage pg v a) (innerMessage pg v b) ∨
      collideAt shaFn (outerInput pg v shaFn parsed a) (outerInput pg v shaFn parsed b) := by
  exact sameRoot_anchor_or_collision pg v shaFn parsed a b (ShakeProjection.address_injective same)

end DeviceBinding.SharedShaReplay.ShakeFork
