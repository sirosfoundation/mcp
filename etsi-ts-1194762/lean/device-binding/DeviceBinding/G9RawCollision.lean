-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalFourUnforge

namespace DeviceBinding.CanonicalFourSlot
open AcceptedTranscript

/-- Two canonical scalar words at the same signed position cannot encode the
same field element unless their original byte arrays agree. -/
theorem rawScalarWord_injective (toScalar : ByteArray → BLSScalar) {a b : ByteArray}
    (ha : (RawIssuerMessage.scalar a).fits .scalar)
    (hb : (RawIssuerMessage.scalar b).fits .scalar)
    (same : RawIssuerMessage.encode toScalar (.scalar a) =
      RawIssuerMessage.encode toScalar (.scalar b)) : a = b := by
  have ea := congrArg ZMod.val same
  change ((unsigned (octets a) : BLSScalar)).val = ((unsigned (octets b) : BLSScalar)).val at ea
  have aBound : unsigned (octets a) < blsOrder := ha.2
  have bBound : unsigned (octets b) < blsOrder := hb.2
  rw [ZMod.val_natCast_of_lt aBound, ZMod.val_natCast_of_lt bBound] at ea
  have len (x : ByteArray) : (octets x).length = x.size := Array.length_toList
  have la := frameUint_unsigned (octets a)
  have lb := frameUint_unsigned (octets b)
  rw [len, ha.1, ea] at la
  rw [len, hb.1] at lb
  simpa only [bytes_octets] using congrArg bytes (la.symm.trans lb)

/-- For an issued and a disclosed value satisfying the same registered kind,
a genuine collision is necessarily between two distinct OCTETS inputs. -/
theorem rawCollision_sameKind (toScalar : ByteArray → BLSScalar) {kind : RawIssuerMessage.Kind}
    {x y : RawIssuerMessage} (hx : x.fits kind) (hy : y.fits kind) (ne : x ≠ y)
    (same : x.encode toScalar = y.encode toScalar) :
    ∃ a b, x = .octets a ∧ y = .octets b ∧ a ≠ b ∧ toScalar a = toScalar b := by
  cases kind <;> cases x <;> cases y <;> simp only [RawIssuerMessage.fits] at hx hy
  · exact ⟨_, _, rfl, rfl, fun eq => ne (congrArg RawIssuerMessage.octets eq), same⟩
  · exact False.elim (ne (congrArg RawIssuerMessage.scalar (rawScalarWord_injective toScalar hx hy same)))

end DeviceBinding.CanonicalFourSlot
