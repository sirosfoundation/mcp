-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import DeviceBinding.P256
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Absence of rational 2-torsion on P-256 and Tom-256

At a root of either cubic, polynomials may be reduced by the rule
`X³ = 3X − b`. Binary powering evaluates `X^p` modulo that rule. A
multiplicative inverse of `X^p − X` in the quotient contradicts Fermat's
identity at every proposed field root. -/

@[expose] public section
namespace DeviceBinding
namespace ShortCurveCubic

variable {p : Nat} [Fact p.Prime]

/-- Coefficients in ascending degree in the quotient by `X³ - 3X + b`. -/
abbrev Coeff (p : Nat) := ZMod p × ZMod p × ZMod p

private def value (v : Coeff p) (x : ZMod p) : ZMod p := v.1 + v.2.1*x + v.2.2*x^2

def times (constant : ZMod p) (a b : Coeff p) : Coeff p :=
  let c₃ := a.2.1 * b.2.2 + a.2.2 * b.2.1
  let c₄ := a.2.2 * b.2.2
  (a.1*b.1 - constant*c₃,
   a.1*b.2.1 + a.2.1*b.1 + 3*c₃ - constant*c₄,
   a.1*b.2.2 + a.2.1*b.2.1 + a.2.2*b.1 + 3*c₄)

private theorem value_times (constant : ZMod p) (a b : Coeff p) (x : ZMod p)
    (hx : x^3 - 3*x + constant = 0) :
    value (times constant a b) x = value a x * value b x := by
  unfold value times
  dsimp only
  linear_combination -(a.2.1*b.2.2 + a.2.2*b.2.1 + x*a.2.2*b.2.2) * hx

def exponent : List Bool → Nat
  | [] => 0
  | bit :: rest => 2 * exponent rest + (if bit then 1 else 0)

def xPower (constant : ZMod p) : List Bool → Coeff p
  | [] => (1,0,0)
  | bit :: rest =>
    let v := xPower constant rest
    let square := times constant v v
    if bit then times constant square (0,1,0) else square

private theorem value_xPower (constant : ZMod p) (bits : List Bool) (x : ZMod p)
    (hx : x^3 - 3*x + constant = 0) : value (xPower constant bits) x = x ^ exponent bits := by
  induction bits with
  | nil => simp [xPower, value, exponent]
  | cons bit rest ih =>
    have hX : value ((0,1,0) : Coeff p) x = x := by simp [value]
    cases bit <;> simp only [xPower, exponent, Bool.false_eq_true, ite_false, ite_true,
      Nat.add_zero, pow_add, pow_one, Nat.mul_comm 2 (exponent rest), pow_mul, pow_two,
      value_times constant _ _ x hx, ih, hX]

def bits256 (p : Nat) := (List.range 256).map p.testBit

def minusX (a : Coeff p) : Coeff p := (a.1,a.2.1-1,a.2.2)

private theorem fermat (x : ZMod p) : x ^ p = x := by
  by_cases hx : x = 0
  · subst x
    exact zero_pow (Fact.out : p.Prime).ne_zero
  · let u := Units.mk0 x hx
    have h := congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) (pow_card_eq_one' (x := u))
    rw [Nat.card_units, Nat.card_zmod] at h
    change x ^ (p - 1) = 1 at h
    calc
      x ^ p = x ^ ((p-1) + 1) := by rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le]
      _ = x := by rw [pow_succ, h, one_mul]

/-- The exponent is the field modulus, and the proposed inverse multiplies to one modulo the cubic. -/
abbrev IsCertificate (constant : ZMod p) (bits : List Bool) (inverse : Coeff p) : Prop :=
  exponent bits = p ∧ times constant (minusX (xPower constant bits)) inverse = (1,0,0)

/-- An inverse of `X^p - X` in the quotient certifies that the cubic has no field root. -/
theorem no_root_of_certificate {constant : ZMod p} {bits : List Bool} {inverse : Coeff p}
    (certificate : IsCertificate constant bits inverse) (x : ZMod p) : x^3 - 3*x + constant ≠ 0 := by
  obtain ⟨hBits, hCert⟩ := certificate
  intro hx
  have hpow := value_xPower constant bits x hx
  rw [hBits, fermat] at hpow
  have hzero : value (minusX (xPower constant bits)) x = 0 := by
    unfold minusX value at *
    dsimp only
    linear_combination hpow
  have hn := value_times constant (minusX (xPower constant bits)) inverse x hx
  rw [hCert, hzero, zero_mul] at hn
  simp [value] at hn

end ShortCurveCubic

namespace P256Cubic

open ShortCurveCubic

private def inverse : Coeff tomOrder :=
  (0xa969487079f1744798bf0de6fded091b66e9d328eb0645fe5d979d1339b7f47f,
   0xa4a08891884100c13323460107a8d28eede4387fa3e6e9bfebec9f6d72d0b5cc,
   0x4cde11cf86cb876cd59cf0115813c55af0ecd3cda667d98bb9a347a56aa74a6d)

set_option maxHeartbeats 1500000 in
/-- The cubic defining P-256 has no root over its specified base field. -/
theorem no_root (x : TomScalar) : x^3 - 3*x + p256B ≠ 0 :=
  no_root_of_certificate (show IsCertificate p256B (bits256 tomOrder) inverse from
    ⟨by decide +kernel, by decide +kernel⟩) x

end P256Cubic
end DeviceBinding
