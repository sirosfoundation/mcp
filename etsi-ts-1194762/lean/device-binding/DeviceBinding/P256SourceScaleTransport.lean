-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.EphPreparedTransport

namespace DeviceBinding.AcceptedTranscript

/-- `none` represents ACL2 `:infinity` or the device wrapper's `:identity`.
A finite result carries the pair of canonical coordinate integers. -/
abbrev P256SourceCoordinates := Option (Nat × Nat)

/-- The arithmetic recursion of Kestrel `curve-scalar-*`, with both ACL2
identity tags represented by `none`. The device wrapper reduces by `n`
before applying this recursion. -/
structure P256SourceScaleRecursion
    (add : P256SourceCoordinates → P256SourceCoordinates → P256SourceCoordinates)
    (scale : P256SourceCoordinates → Nat → P256SourceCoordinates) : Prop where
  zero : ∀ p, scale p 0 = none
  one : ∀ p, scale p 1 = p
  even : ∀ p m, 0 < m → scale p (2 * m) = add (scale p m) (scale p m)
  odd : ∀ p m, 0 < m → scale p (2 * m + 1) = add p (scale p (2 * m))

variable {add : P256SourceCoordinates → P256SourceCoordinates → P256SourceCoordinates}
variable {scale : P256SourceCoordinates → Nat → P256SourceCoordinates}

/-- The source recursion agrees with natural multiplication on the canonical
curve, given the source addition law on canonical points and its identity.
Induction only applies `add` to images of native points. -/
theorem P256SourceScaleRecursion.nsmul (program : P256SourceScaleRecursion add scale)
    (addCorrect : ∀ a b : P256Point,
      add (p256CanonicalCoordinates a) (p256CanonicalCoordinates b) = p256CanonicalCoordinates (a + b))
    (p : P256Point) (n : Nat) :
    scale (p256CanonicalCoordinates p) n = p256CanonicalCoordinates (n • p) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      rw [program.zero, zero_nsmul]
      rfl
    by_cases ho : n = 1
    · subst n
      rw [program.one, one_nsmul]
    let m := n / 2
    have positive : 0 < m := by dsimp [m]; omega
    by_cases hEven : n % 2 = 0
    · have hForm : n = 2 * m := by dsimp [m]; omega
      have hm : m < n := by omega
      rw [hForm, program.even _ _ positive, ih m hm, addCorrect, two_mul, add_nsmul]
    · have hForm : n = 2 * m + 1 := by dsimp [m]; omega
      have hm : 2 * m < n := by omega
      rw [hForm, program.odd _ _ positive, ih (2 * m) hm, addCorrect, add_nsmul,
        one_nsmul, add_comm p]

/-- This is exactly the original SM scale including the source wrapper's
reduction by the P-256 group order. -/
theorem P256SourceScaleRecursion.round (program : P256SourceScaleRecursion add scale)
    (addCorrect : ∀ a b : P256Point,
      add (p256CanonicalCoordinates a) (p256CanonicalCoordinates b) = p256CanonicalCoordinates (a + b))
    (p : P256Point) (alpha : Nat) :
    p256CanonicalCoordinates (p256RoundMultiple p alpha) =
      scale (p256CanonicalCoordinates p) (alpha % p256Order) := by
  rw [program.nsmul addCorrect]
  change p256CanonicalCoordinates ((alpha : P256Scalar).val • p) = _
  rw [ZMod.val_natCast]

/-- A natural modular inverse satisfying the source residue equation has the
same field value as native inversion. This is the only inverse fact required
from `pfield::inv` on the checked nonzero nonce-x residue. -/
theorem p256SourceInverse_eq (r inv : Nat) (check : (r * inv) % p256Order = 1)
    (nonzero : (r : P256Scalar) ≠ 0) : (inv : P256Scalar) = (r : P256Scalar)⁻¹ := by
  have h : (r : P256Scalar) * (inv : P256Scalar) = 1 := by
    simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] using
      congrArg (fun n : Nat => (n : P256Scalar)) check
  apply mul_left_cancel₀ nonzero
  exact h.trans (mul_inv_cancel₀ nonzero).symm

/-- Link uses the registered generator and the reduced product of the original
SHA message representative and inverse of the original x residue. -/
theorem P256SourceScaleRecursion.link (program : P256SourceScaleRecursion add scale)
    (addCorrect : ∀ a b : P256Point,
      add (p256CanonicalCoordinates a) (p256CanonicalCoordinates b) = p256CanonicalCoordinates (a + b))
    (representative x inv : Nat)
    (nonzero : (x : P256Scalar) ≠ 0)
    (inverseCheck : ((x % p256Order) * inv) % p256Order = 1) :
    p256CanonicalCoordinates (linkGeneratorMultiple ((representative : P256Scalar) / (x : P256Scalar))) =
      scale (p256CanonicalCoordinates p256Generator) ((representative * inv) % p256Order) := by
  rw [program.nsmul addCorrect]
  have reducedNonzero : ((x % p256Order : Nat) : P256Scalar) ≠ 0 := by
    simpa only [ZMod.natCast_mod] using nonzero
  have invField : (inv : P256Scalar) = (x : P256Scalar)⁻¹ := by
    simpa only [ZMod.natCast_mod] using p256SourceInverse_eq _ _ inverseCheck reducedNonzero
  have h : ((representative * inv : Nat) : P256Scalar) = (representative : P256Scalar) / (x : P256Scalar) := by
    rw [Nat.cast_mul, invField, div_eq_mul_inv]
  change p256CanonicalCoordinates (((representative : P256Scalar) / (x : P256Scalar)).val • p256Generator) = _
  rw [← h, ZMod.val_natCast]

variable {Bls Tom : Type} {limbs coreCount L : Nat} {profile : Profile}
variable {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}
variable {wire : CanonicalSelectedBbsReadback r envelope input}

/-- The source decompressor's admitted coordinate bounds, residue equation
and original SEC1 reframe determine exactly the prepared Lean nonce pair. -/
theorem preparedNonceCoordinates_of_source (frame : CanonicalSelectedEphFrame wire)
    (x y : Nat) (hx : x < tomOrder) (hy : y < tomOrder)
    (curve : ((y : Int) ^ 2) % (tomOrder : Int) =
      ((x : Int) ^ 3 - 3 * x + (p256BInteger : Int)) % (tomOrder : Int))
    (sourceFrame : frame.proof.wire.tail.noncePoint = frameSec1Finite x y) :
    preparedNonceCoordinates frame = (x, y) := by
  obtain ⟨source, sourceRead, sourceCoordinates⟩ := readP256Compressed_of_residue hx hy curve
  have nativeRead : readP256Compressed frame.proof.wire.tail.noncePoint = some frame.points.noncePoint := by
    rw [preparedNonceCoordinates_frame frame]
    exact readP256Compressed_of_coordinates (preparedNonceCoordinates_eq frame)
  rw [← sourceFrame, nativeRead] at sourceRead
  rw [← Option.some.inj sourceRead] at sourceCoordinates
  exact Option.some.inj ((preparedNonceCoordinates_eq frame).symm.trans sourceCoordinates)

/-- The wrapper's exact scale at every original SM `alpha`. -/
theorem P256SourceScaleRecursion.preparedSM (program : P256SourceScaleRecursion add scale)
    (addCorrect : ∀ a b : P256Point,
      add (p256CanonicalCoordinates a) (p256CanonicalCoordinates b) = p256CanonicalCoordinates (a + b))
    (frame : CanonicalSelectedEphFrame wire) (i : SMRound) :
    p256CanonicalCoordinates (p256RoundMultiple frame.points.noncePoint (frame.proof.responses.sm i).alpha) =
      scale (some (preparedNonceCoordinates frame)) ((frame.proof.responses.sm i).alpha % p256Order) := by
  simpa only [preparedNonceCoordinates_eq] using program.round addCorrect frame.points.noncePoint
    (frame.proof.responses.sm i).alpha

private theorem p256Coordinates_of_some {p : P256Point} {xy : Nat × Nat}
    (h : p256CanonicalCoordinates p = some xy) : p256Coordinates p = ((xy.1 : TomScalar), (xy.2 : TomScalar)) := by
  cases p with
  | zero => cases h
  | some x y hEq =>
    have hp : (x.val, y.val) = xy := Option.some.inj h
    rw [← hp]
    simp [p256Coordinates]

/-- The link H-point returned by the source wrapper on the exact prepared
message and x residue has the native field coordinates. -/
theorem P256SourceScaleRecursion.preparedLink (program : P256SourceScaleRecursion add scale)
    (addCorrect : ∀ a b : P256Point,
      add (p256CanonicalCoordinates a) (p256CanonicalCoordinates b) = p256CanonicalCoordinates (a + b))
    (frame : CanonicalSelectedEphFrame wire) (rows : RetainedEphPointRows Bls Tom limbs r.transfer.reps)
    (answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc)
    (messageHash : ByteArray → P256Scalar) (inv : Nat) (hPoint : Nat × Nat)
    (nonzero : (preparedNonceCoordinates frame).1 % p256Order ≠ 0)
    (inverseCheck : (((preparedNonceCoordinates frame).1 % p256Order) * inv) % p256Order = 1)
    (sourceReturns : scale (p256CanonicalCoordinates p256Generator)
      (((messageHash frame.message).val * inv) % p256Order) = some hPoint) :
    (preparedLinkInputs frame rows answer messageHash hPoint).p256ScaleMatches := by
  have fieldNonzero : ((preparedNonceCoordinates frame).1 : P256Scalar) ≠ 0 := by
    intro hz
    apply nonzero
    simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val hz
  have h := p256Coordinates_of_some ((program.link addCorrect (messageHash frame.message).val
    (preparedNonceCoordinates frame).1 inv fieldNonzero inverseCheck).trans sourceReturns)
  simpa only [preparedLinkInputs, SocketLinkInputs.p256ScaleMatches, SocketLinkInputs.nonceX,
    ZMod.natCast_mod] using h

end DeviceBinding.AcceptedTranscript
