-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2DeviceContext
import DeviceBinding.G2HolderReadback

/-! # Construct the device witness at the registered BBS commitment positions -/

namespace DeviceBinding.AcceptedTranscript.G2

variable {L N k limbs : Nat} {base : BbsEphRequest limbs N L}
variable {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable (ctx : RegisteredFrameContext base date pm)
variable (core : CoreOpenings L N) (cap sets : Nat) (digest : ByteArray → BindingDigest)
variable (d : P256Scalar)

local notation "D" => core.points base.pedersen
local notation "C" => ctx.deviceContext D cap sets digest
local notation "positions" => base.layout.layout.position ∘ Fin.cast (ctx.deviceContext_length D cap sets digest)

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Each limb and its blinding come from the original core openings in EV-3 order. -/
def registeredDeviceWitness : SharedBitLocalPrivacy.Witness C :=
  enrolledWitness C core positions d

theorem registeredDeviceWitness_admitted (hd : d ≠ 0)
    (enrolled : DeviceEnrollment base.transfer.bx (d • p256Generator))
    (limbsMatch : List.ofFn (fun j => (core.opening (positions j)).1.val) = enrolled.issuedLimbs)
    (blsSpan : ∃ f : BLSScalar, base.pedersen.Y0 = f • base.pedersen.Y1)
    (tomSpan : ∃ f : TomScalar, tomGT = f • tomHT) :
    SharedBitLocalPrivacy.Admitted C (registeredDeviceWitness ctx core cap sets digest d) := by
  apply enrolledWitness_admitted C core positions d hd enrolled limbsMatch
  · exact ctx.deviceContext_commitment D cap sets digest
  · exact blsSpan
  · exact tomSpan

end DeviceBinding.AcceptedTranscript.G2
