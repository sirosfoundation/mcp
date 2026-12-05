-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.KestrelShortAffine

namespace DeviceBinding.AcceptedTranscript

set_option maxHeartbeats 1500000

/-- Kestrel affine group law instantiated at P-256's coordinate prime. -/
def kestrelP256AffineAdd := KestrelShortAffine.add tomOrder

private theorem p256Words (p : P256Point) :
    KestrelShortAffine.coordinates p256B p = p256CanonicalCoordinates p := by
  cases p <;> rfl

theorem kestrelP256AffineAdd_correct (a b : P256Point) :
    kestrelP256AffineAdd (p256CanonicalCoordinates a) (p256CanonicalCoordinates b) =
      p256CanonicalCoordinates (a + b) := by
  rw [← p256Words a, ← p256Words b, ← p256Words (a + b)]
  exact KestrelShortAffine.add_correct p256B (by decide) a b

def kestrelP256NaturalScale := KestrelShortAffine.naturalScale tomOrder

theorem kestrelP256NaturalScale_recursion :
    P256SourceScaleRecursion kestrelP256AffineAdd kestrelP256NaturalScale :=
  KestrelShortAffine.naturalScale_recursion tomOrder

/-- The canonicalized source implementation, including its initial scalar
reduction, agrees with native scaling on every admitted point. -/
theorem kestrelP256Scale_eq_native (p : P256Point) (scalar : Nat) :
    kestrelP256NaturalScale (p256CanonicalCoordinates p) (scalar % p256Order) =
      p256CanonicalCoordinates (p256RoundMultiple p scalar) :=
  (kestrelP256NaturalScale_recursion.round kestrelP256AffineAdd_correct p scalar).symm

variable {Bls Tom : Type} {limbs coreCount L : Nat} {profile : Profile}
variable {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}
variable {wire : CanonicalSelectedBbsReadback r envelope input}

/-- In a selected SM round the source takes precisely the finite frame point
and the original integer `alpha`. -/
theorem kestrelP256Scale_preparedSM (frame : CanonicalSelectedEphFrame wire) (i : SMRound) :
    p256CanonicalCoordinates (p256RoundMultiple frame.points.noncePoint (frame.proof.responses.sm i).alpha) =
      kestrelP256NaturalScale (some (preparedNonceCoordinates frame))
        ((frame.proof.responses.sm i).alpha % p256Order) :=
  kestrelP256NaturalScale_recursion.preparedSM kestrelP256AffineAdd_correct frame i

/-- The selected H point is the source generator scale at the exact message
representative and Kestrel inverse of the nonce-x residue. -/
theorem kestrelP256Scale_preparedLink (frame : CanonicalSelectedEphFrame wire)
    (rows : RetainedEphPointRows Bls Tom limbs r.transfer.reps)
    (answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc)
    (messageHash : ByteArray → P256Scalar) (hPoint : Nat × Nat)
    (nonzero : (preparedNonceCoordinates frame).1 % p256Order ≠ 0)
    (sourceReturns : kestrelP256NaturalScale (p256CanonicalCoordinates p256Generator)
      (((messageHash frame.message).val * Nat.powMod ((preparedNonceCoordinates frame).1 % p256Order)
        (p256Order - 2) p256Order) % p256Order) = some hPoint) :
    (preparedLinkInputs frame rows answer messageHash hPoint).p256ScaleMatches := by
  let x := (preparedNonceCoordinates frame).1
  let a : P256Scalar := x
  have ha : a.val = x % p256Order := ZMod.val_natCast p256Order x
  have ha0 : a ≠ 0 := fun h => nonzero (ha.symm.trans (h ▸ ZMod.val_zero))
  have hInv := KestrelShortAffine.primeInverseWord_val (by decide : 2 < p256Order) a
  have hProduct : (x % p256Order * Nat.powMod (x % p256Order) (p256Order - 2) p256Order) % p256Order = 1 := by
    rw [← ha, hInv, ← ZMod.val_mul, mul_inv_cancel₀ ha0]
    exact (by decide : (1 : P256Scalar).val = 1)
  exact kestrelP256NaturalScale_recursion.preparedLink kestrelP256AffineAdd_correct frame rows answer
    messageHash _ hPoint nonzero hProduct sourceReturns

end DeviceBinding.AcceptedTranscript
