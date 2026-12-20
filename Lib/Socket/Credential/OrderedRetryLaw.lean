-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedRetry

/-! # The next call on supported outcomes of the first call

The first call runs without the extra verifier read. Refusal has mass
one half. After refusal its retained writes force another refusal.
After release the next verifier can ask for one additional fresh bit.
-/

namespace Socket.Credential.OrderedProbe
open OracleComp OracleSpec FiniteProbe ENNReal
set_option maxHeartbeats 1500000

def first (v p c b y : Bool) : Output :=
  ((if y then some (expand (pack v c p b y)) else none,written p c b y),
    if y then some true else none,written p c b y)

theorem first_law (m p : Bool) :
    call m false (start p) = (do
      let r ← $ᵗ Bool
      let c ← $ᵗ Bool
      let b ← $ᵗ Bool
      let y ← $ᵗ Bool
      pure (first (masked m r) p c b y)) := by
  change observed m p false = _
  simp only [observed,real,stage,map_bind,bind_assoc,pure_bind]
  refine bind_congr fun r => bind_congr fun c => bind_congr fun b => bind_congr fun y => ?_
  cases y with
  | false => rw [(late _ _ _ _ _).1,map_pure]; rfl
  | true => rw [released,map_pure]; rfl

theorem initial_release (m p : Bool) :
    (fun z => z.1.1.isSome) <$> call m false (start p) =ᵈ ($ᵗ Bool : ProbComp Bool) := by
  rw [first_law]
  simp only [map_bind,map_pure]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Bool) _)
  refine EvalDistEq.bind_right _ fun _ => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Bool) _)
  refine EvalDistEq.bind_right _ fun _ => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Bool) _)
  refine EvalDistEq.bind_right _ fun _ => ?_
  have eq : ∀ v c b y, (first v p c b y).1.1.isSome = y :=
    fun v c b y => by cases y <;> rfl
  simp only [eq, bind_pure]
  exact EvalDistEq.rfl

theorem first_refusal (m p : Bool) :
    Pr{let z ← call m false (start p)}[z.1.1 = none] = (2 : ℝ≥0∞)⁻¹ := by
  have E := (initial_release m p).prEvent_eq (· = false)
  rw [prEvent_map,SampleableType.prEvent_uniformSample_eq_singleton] at E
  simpa using E

theorem first_support {m p : Bool} {z : Output} (h : z ∈ support (call m false (start p))) :
    ∃ v c b y, z = first v p c b y := by
  simp only [first_law,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨r,_,c,_,b,_,y,_,e⟩ := h
  exact ⟨masked m r,c,b,y,e⟩

/-- The probability statement concerns the actual second call using
the saved table. It holds for every supported refused outcome. -/
theorem after_refusal {m p : Bool} {z : Output} (h : z ∈ support (call m false (start p)))
    (stop : z.1.1 = none) (extra : Bool) :
    z.1.2 = z.2.2 ∧ z.2.1 = none ∧ z.2.2 .prior = some p ∧
    (∃ b, z.2.2 .branch = some b ∧ z.2.2 (.child b) = some false) ∧
    call m extra z.2.2 =ᵈ (pure z : ProbComp Output) ∧
    Pr{let r ← call m extra z.2.2}[¬ Ordered.Success false r] = 1 := by
  obtain ⟨v,c,b,y,rfl⟩ := first_support h
  cases y with
  | false =>
    exact ⟨rfl,rfl,rfl,⟨b,rfl,Function.update_self ..⟩,refused m p c b extra,
      refused_failure m p c b extra⟩
  | true => contradiction

def auditView (z : Output) := (z.1.1.isSome,z.1.2,z.2)

theorem after_release {m p : Bool} {z : Output} (h : z ∈ support (call m false (start p)))
    (sent : z.1.1.isSome) :
    z.1.2 = z.2.2 ∧ z.2.1 = some true ∧ z.2.2 .audit = none ∧
    auditView <$> call m true z.2.2 =ᵈ
      (fun a => (true,z.2.2,some a,Function.update z.2.2 Key.audit (some a))) <$>
        ($ᵗ Bool : ProbComp Bool) := by
  obtain ⟨v,c,b,y,rfl⟩ := first_support h
  cases y with
  | false => contradiction
  | true =>
    refine ⟨rfl,rfl,rfl,?_⟩
    simp only [call,first,map_bind,fresh_audit,Functor.map_map]
    exact EvalDistEq.bind_const ($ᵗ Bool : ProbComp Bool)
      ((fun a => (true,written p c b true,some a,
        Function.update (written p c b true) Key.audit (some a))) <$> ($ᵗ Bool : ProbComp Bool))

end Socket.Credential.OrderedProbe
