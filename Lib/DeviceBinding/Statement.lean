-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import DeviceBinding.Challenges

/-! # The parsed statement and issued P-256 coordinates (A.7.2.4) -/

@[expose] public section

namespace DeviceBinding

/-- Recompose little-endian base-2^bx limbs exactly as natural numbers. -/
def fromLimbs (bx : Nat) (limbs : List Nat) : Nat :=
  limbs.foldr (fun limb tail => limb + 2^bx * tail) 0

def keyXY (bx : Nat) (ms : List Nat) : Nat × Nat :=
  let k := (256 + bx - 1) / bx
  (fromLimbs bx (ms.take k), fromLimbs bx (ms.drop k))

/-- The issued limbs recompose to canonical coordinates on the affine P-256 curve. -/
def IsDeviceEncoding (bx : Nat) (ms : List Nat) : Prop :=
  let k := (256 + bx - 1) / bx
  let xy := keyXY bx ms
  let b := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
  (bx = 64 ∨ bx = 96 ∨ bx = 128) ∧ ms.length = 2 * k ∧
  (∀ m ∈ ms, m < 2 ^ bx) ∧ xy.1 < coordinatePrime ∧ xy.2 < coordinatePrime ∧
  (xy.2^2 + 3*xy.1) % coordinatePrime = (xy.1^3 + b) % coordinatePrime

structure PublicStatement (G1 : Type) where
  limbBits : Nat
  commitments : List G1
  message : ByteArray

structure BindingCollision (F : Type) where
  first : F × F
  second : F × F

end DeviceBinding
