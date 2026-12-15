-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Pseudonym.Prover

/-! # A direct nonidentity mask for a polynomial pseudonym

This is an alternate ideal-field sampler. It does not change the
registered sampler. Use one uniform nonzero field element and a full
independent mask. Correct the coefficient of degree zero so that
the mask polynomial at the scope is that element.

The real prover has no exceptional mask. For a fixed challenge, the
simulator must avoid the public point c times the pseudonym. It
compares that point to u times the scope point, replacing u by zero
on equality. It never needs a scalar logarithm. -/

namespace DeviceBinding.PMDirect

open Pseudonym OracleComp

set_option maxHeartbeats 1300000

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}

abbrev Coins (F : Type) [Field F] (k : ℕ) := Fˣ × Openings F k

def value (z : F) (a : Openings F k) : F := polynomialValue z fun i => (a i).1

def correct (h : 1 ≤ k) (z : F) (a : Openings F k) (u : F) : Openings F k :=
  a + Pi.single (⟨0,h⟩ : Fin k) (u - value z a,0)

def mask (h : 1 ≤ k) (z : F) (r : Coins F k) : Openings F k :=
  correct h z r.2 (r.1 : F)

theorem value_add (z : F) (a b : Openings F k) :
    value z (Add.add a b) = value z a + value z b := by
  rw [show Add.add a b = (fun i => a i + b i) from rfl]
  simp [value,polynomialValue,add_mul,Finset.sum_add_distrib]

theorem value_scale (z c : F) (a : Openings F k) :
    value z (c • a) = c * value z a := by
  simp [value,polynomialValue,mul_assoc,Finset.mul_sum]

theorem value_single (h : 1 ≤ k) (z u : F) :
    value z (Pi.single (⟨0,h⟩ : Fin k) (u,0)) = u := by
  unfold value polynomialValue
  rw [Finset.sum_eq_single (⟨0,h⟩ : Fin k)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem adjusted (h : 1 ≤ k) (z : F) (a : Openings F k) (u : F) :
    value z (correct h z a u) = u := by
  exact (value_add z a (Pi.single (⟨0,h⟩ : Fin k) (u - value z a,0))).trans (by
    rw [value_single, add_sub_cancel])

theorem shift (h : 1 ≤ k) (z : F) (a b : Openings F k) (u : F) :
    correct h z (Add.add a b) (u + value z b) = Add.add (correct h z a u) b := by
  rw [correct, correct, value_add, add_sub_add_right_eq_sub]
  exact add_right_comm a b _

variable (pg : Socket.PedGens G) (s : Statement F G k)

theorem second (a : Openings F k) :
    (representation pg s a).2 = value s.z a • s.op :=
  weighted_sum_eq_polynomial s (fun i => (a i).1)

theorem nonzero (h : 1 ≤ k) (r : Coins F k) (op : s.op ≠ 0) :
    (representation pg s (mask h s.z r)).2 ≠ 0 := by
  rw [second,mask,adjusted]
  exact smul_ne_zero r.1.ne_zero op

variable [DecidableEq F]

/-- Used only in the proof. Add a fixed scalar to a nonzero draw,
then exchange the forbidden value with zero. -/
def translate (b : F) (u : Fˣ) : Fˣ :=
  Units.mk0 ((Equiv.swap b 0) ((u : F) + b)) (by
    intro hit
    have same := (Equiv.swap b 0).injective (hit.trans (Equiv.swap_apply_left b 0).symm)
    exact u.ne_zero (add_right_cancel (same.trans (zero_add b).symm)))

theorem translate_bijective [Finite F] (b : F) : Function.Bijective (translate b) := by
  apply Finite.injective_iff_bijective.mp
  intro u v huv
  have E := congrArg Units.val huv
  exact Units.ext (add_right_cancel ((Equiv.swap b 0).injective E))

variable [DecidableEq G]

/-- Computed from public data and simulator coins only. -/
def permitted (c : F) (u : Fˣ) : F :=
  if (u : F) • s.op = c • s.nym then 0 else (u : F)

def publicResponse (h : 1 ≤ k) (c : F) (r : Coins F k) : Openings F k :=
  correct h s.z r.2 (permitted s c r.1)

omit [DecidableEq F] in
theorem not_forbidden (op : s.op ≠ 0) (c : F) (u : Fˣ) :
    permitted s c u • s.op ≠ c • s.nym := by
  unfold permitted
  split
  next h =>
    rw [zero_smul,← h]
    exact (smul_ne_zero u.ne_zero op).symm
  next h => exact h

omit [DecidableEq F] in
theorem avoids (h : 1 ≤ k) (op : s.op ≠ 0) (c : F) (r : Coins F k) :
    ((Pseudonym.fs pg).firstMsg s (c,publicResponse s h c r)).2 ≠ 0 := by
  change (representation pg s _).2 - c • s.nym ≠ 0
  rw [second,publicResponse,adjusted]
  exact sub_ne_zero.mpr (not_forbidden s op c r.1)

theorem permitted_translate (op : s.op ≠ 0) (c b : F)
    (eq : b • s.op = c • s.nym) (u : Fˣ) :
    permitted s c (translate b u) = (u : F) + b := by
  have ne : (u : F) + b ≠ b :=
    fun h => u.ne_zero (add_right_cancel (h.trans (zero_add b).symm))
  unfold permitted
  rw [← eq]
  have val : (translate b u : F) = Equiv.swap b 0 ((u : F) + b) := rfl
  rw [val]
  by_cases zero : (u : F) + b = 0
  · rw [zero,Equiv.swap_apply_right,ite_eq_left rfl]
  · rw [Equiv.swap_apply_of_ne_of_ne ne zero]
    exact ite_eq_right (fun h => ne (smul_left_injective F op h))

def permute (z c : F) (w : Openings F k) (r : Coins F k) : Coins F k :=
  (translate (value z (c • w)) r.1, Add.add r.2 (c • w))

theorem permute_bijective [Finite F] (z c : F) (w : Openings F k) :
    Function.Bijective (permute z c w) := by
  apply Finite.injective_iff_bijective.mp
  intro a b eq
  have E := Prod.mk.inj eq
  exact Prod.ext ((translate_bijective _).injective E.1) (add_right_cancel E.2)

theorem transport (h : 1 ≤ k) {w : Openings F k}
    (hw : ValidWitness pg s w) (c : F) (r : Coins F k) :
    publicResponse s h c (permute s.z c w r) = responseShift c w (mask h s.z r) := by
  have eq : value s.z (c • w) • s.op = c • s.nym := by
    rw [value_scale,mul_smul,← second pg s,hw.2.2]
    rfl
  change correct h s.z (Add.add r.2 (c • w))
    (permitted s c (translate (value s.z (c • w)) r.1)) = Add.add (correct h s.z r.2 (r.1 : F)) (c • w)
  rw [permitted_translate s hw.1.2.2.1 c _ eq,shift]

theorem response_law [Finite F] [SampleableType (Coins F k)] (h : 1 ≤ k)
    {w : Openings F k} (hw : ValidWitness pg s w) (c : F) :
    (fun r => responseShift c w (mask h s.z r)) <$> ($ᵗ Coins F k) =ᵈ
      publicResponse s h c <$> ($ᵗ Coins F k) := by
  have eq := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (permute_bijective s.z c w)).map (publicResponse s h c)
  rw [Functor.map_map] at eq
  have E : (fun r => publicResponse s h c (permute s.z c w r)) =
      fun r => responseShift c w (mask h s.z r) :=
    funext fun r => transport pg s h hw c r
  rw [E] at eq
  exact eq

end DeviceBinding.PMDirect
