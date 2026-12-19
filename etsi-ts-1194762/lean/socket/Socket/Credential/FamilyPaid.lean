-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyScreen

/-! Composition for public repeat-until-success simulation. The outer
option is a simulator timeout. A genuine wallet stop is still an element
of A or B and must be retained by the continuation. -/

namespace Socket.Credential.Screen
open OracleComp OracleSpec ENNReal
set_option maxHeartbeats 850000
variable {A B : Type} (p : ProbComp A) (q : ProbComp (Option A))
    (v : ℝ≥0∞)

def Paid : Prop := ∀ E : Option A → Prop, ¬ E none →
  Pr{let z ← q}[E z] = v * Pr{let z ← p}[E (some z)]

def forward (f : A → ProbComp (Option B)) : Option A → ProbComp (Option B)
  | none => pure none
  | some a => f a

theorem pass (f : A → ProbComp (Option B)) (paid : Paid p q v)
    (E : Option B → Prop) (miss : ¬ E none) :
    Pr{let z ← q >>= forward f}[E z] =
      v * Pr{let z ← p >>= f}[E z] := by
  have eq : ((some <$> p) >>= forward f) = p >>= f := by rw [bind_map_left]; rfl
  rw [← eq,prEvent_bind_eq_tsum,prEvent_bind_eq_tsum,← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  cases z with
  | none =>
    have off : Pr{let z ← forward f none}[E z] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ (by simp [forward,miss])
    rw [off,mul_zero,mul_zero,mul_zero]
  | some a =>
    rw [paid (fun i => i = some a) (by simp),prEvent_map,mul_assoc]

theorem chain (f : A → ProbComp B) (g : A → ProbComp (Option B)) (u : ℝ≥0∞)
    (paid : Paid p q v) (next : ∀ a ∈ support p, Paid (f a) (g a) u) :
    Paid (p >>= f) (q >>= forward g) (v * u) := by
  intro E miss
  rw [pass p q v g paid E miss,mul_assoc,prEvent_bind_eq_tsum,
    prEvent_bind_eq_tsum]
  apply congrArg (v * ·)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  by_cases ok : a ∈ support p
  · rw [next a ok E miss,mul_left_comm]
  · have zero : Pr{let z ← p}[z = a] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz e => ok (e ▸ hz))
    rw [zero,zero_mul,zero_mul,mul_zero]

end Socket.Credential.Screen
