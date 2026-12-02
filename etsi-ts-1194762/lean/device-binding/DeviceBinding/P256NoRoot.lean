-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import DeviceBinding.P256
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Absence of rational 2-torsion on P-256

At a root of the P-256 cubic, polynomials may be reduced by the rule
`X³ = 3X − b`. Binary powering evaluates `X^p` modulo that rule. A
multiplicative inverse of `X^p − X` in the quotient contradicts Fermat's
identity at every proposed field root. -/

@[expose] public section
namespace DeviceBinding
namespace P256Cubic

private abbrev Coeff := TomScalar × TomScalar × TomScalar

private def value (v : Coeff) (x : TomScalar) : TomScalar := v.1 + v.2.1*x + v.2.2*x^2

private def times (a b : Coeff) : Coeff :=
  let c₃ := a.2.1 * b.2.2 + a.2.2 * b.2.1
  let c₄ := a.2.2 * b.2.2
  (a.1*b.1 - p256B*c₃,
   a.1*b.2.1 + a.2.1*b.1 + 3*c₃ - p256B*c₄,
   a.1*b.2.2 + a.2.1*b.2.1 + a.2.2*b.1 + 3*c₄)

private theorem value_times (a b : Coeff) (x : TomScalar)
    (hx : x^3 - 3*x + p256B = 0) :
    value (times a b) x = value a x * value b x := by
  unfold value times
  dsimp only
  linear_combination -(a.2.1*b.2.2 + a.2.2*b.2.1 + x*a.2.2*b.2.2) * hx

private def exponent : List Bool → Nat
  | [] => 0
  | bit :: rest => 2 * exponent rest + (if bit then 1 else 0)

private def xPower : List Bool → Coeff
  | [] => (1,0,0)
  | bit :: rest =>
    let v := xPower rest
    let square := times v v
    if bit then times square (0,1,0) else square

private theorem value_xPower (bits : List Bool) (x : TomScalar)
    (hx : x^3 - 3*x + p256B = 0) : value (xPower bits) x = x ^ exponent bits := by
  induction bits with
  | nil => simp [xPower, value, exponent]
  | cons bit rest ih =>
    have hX : value ((0,1,0) : Coeff) x = x := by simp [value]
    cases bit <;> simp only [xPower, exponent, Bool.false_eq_true, ite_false, ite_true,
      Nat.add_zero, pow_add, pow_one, Nat.mul_comm 2 (exponent rest), pow_mul, pow_two,
      value_times _ _ x hx, ih, hX]

private def primeBits := (List.range 256).map tomOrder.testBit

private def inverse : Coeff :=
  (0xa969487079f1744798bf0de6fded091b66e9d328eb0645fe5d979d1339b7f47f,
   0xa4a08891884100c13323460107a8d28eede4387fa3e6e9bfebec9f6d72d0b5cc,
   0x4cde11cf86cb876cd59cf0115813c55af0ecd3cda667d98bb9a347a56aa74a6d)

private def minusX (a : Coeff) : Coeff := (a.1,a.2.1-1,a.2.2)

private theorem fermat (x : TomScalar) : x ^ tomOrder = x := by
  by_cases hx : x = 0
  · subst x
    exact zero_pow (by decide : tomOrder ≠ 0)
  · let u := Units.mk0 x hx
    have h := congrArg (fun v : TomScalarˣ => (v : TomScalar)) (pow_card_eq_one' (x := u))
    rw [Nat.card_units, Nat.card_zmod] at h
    change x ^ (tomOrder - 1) = 1 at h
    calc
      x ^ tomOrder = x ^ ((tomOrder-1) + 1) := by rfl
      _ = x := by rw [pow_succ, h, one_mul]

set_option maxHeartbeats 1500000 in
private theorem inverse_certificate : times (minusX (xPower primeBits)) inverse = (1,0,0) := by
  decide +kernel

/-- The cubic defining P-256 has no root over its specified base field. -/
theorem no_root (x : TomScalar) : x^3 - 3*x + p256B ≠ 0 := by
  intro hx
  have hpow := value_xPower primeBits x hx
  rw [show exponent primeBits = tomOrder by decide +kernel, fermat] at hpow
  have hzero : value (minusX (xPower primeBits)) x = 0 := by
    unfold minusX value at *
    dsimp only
    linear_combination hpow
  have hn := value_times (minusX (xPower primeBits)) inverse x hx
  rw [inverse_certificate, hzero, zero_mul] at hn
  simp [value] at hn

end P256Cubic
end DeviceBinding
