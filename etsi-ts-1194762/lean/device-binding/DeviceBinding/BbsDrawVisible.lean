-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDrawOne

/-! # Public simulation of refusals without the issuer secret

The issuance record and actual signature are used by the scoring
experiment. The observer sees an outer refusal, or an inner wallet
result that still distinguishes abort and shows the table. -/

namespace DeviceBinding.BbsDraw
open MeasureTheory Star Socket Socket.Credential AnonymousEnrollment OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000

def flag (x e : BLSScalar) : Bool := decide (e = 0 ∨ x + e = 0)

theorem publicFlag (x : BLSScalar) (key : x ≠ 0) :
    flag x <$> exponents =ᵈ flag 1 <$> exponents := by
  let : MeasurableSpace Bool := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  apply Measure.ext
  intro s _
  have events (k : BLSScalar) :
      𝒟[flag k <$> exponents] s =
      Pr{let e ← exponents}[flag k e ∈ s] := by
    have h := prEvent_eq_evalDist_of_discrete (flag k <$> exponents) (fun b => b ∈ s)
    rw [prEvent_map] at h
    exact h.symm
  rw [events,events]
  have yes : Pr{let e ← exponents}[flag x e = true] =
      Pr{let e ← exponents}[flag 1 e = true] := by
    simp only [flag,decide_eq_true_eq]
    exact (excluded x key).trans (excluded 1 one_ne_zero).symm
  have no : Pr{let e ← exponents}[flag x e ≠ true] =
      Pr{let e ← exponents}[flag 1 e ≠ true] := by
    rw [prEvent_not_eq_one_sub,prEvent_not_eq_one_sub,yes]
  by_cases a : true ∈ s <;> by_cases b : false ∈ s
  · have all : ∀ t : Bool, t ∈ s := by intro t;cases t <;> assumption
    simp only [all]
  · have iff : ∀ t : Bool, t ∈ s ↔ t = true := by intro t;cases t <;> simp [a,b]
    simp only [iff]
    exact yes
  · have iff : ∀ t : Bool, t ∈ s ↔ t ≠ true := by intro t;cases t <;> simp [a,b]
    simp only [iff]
    exact no
  · have empty : ∀ t : Bool, t ∉ s := by intro t;cases t <;> assumption
    simp only [empty]

variable {L : ℕ} {G A : Type} [AddCommGroup G] [Module BLSScalar G]
    (g : SigGens G L) (dom x : BLSScalar) (M : Fin L → BLSScalar)
    (next : G → BLSScalar → ProbComp A)

def observe (z : Run G L A) : Option A := z.map (fun v => v.2.2)
noncomputable def model (view : ProbComp A) : ProbComp (Option A) := do
  let stop ← flag 1 <$> exponents
  if stop then pure none else some <$> view

theorem visible (key : x ≠ 0) (nz : Bm g dom M ≠ 0) (view : ProbComp A)
    (eq : ∀ a e, e ≠ 0 → SigEq g dom x M a e → next a e =ᵈ view) :
    observe <$> issue g dom x M next =ᵈ model view := by
  unfold model issue
  refine EvalDistEq.trans ?_ ((publicFlag x key).bind_left
    (fun stop => if stop then pure none else some <$> view))
  rw [map_bind,bind_map_left]
  refine EvalDistEq.bind_right exponents fun e => ?_
  by_cases bad : e = 0 ∨ x + e = 0
  · have refuse : checkedBbsSign g dom x e M = none := by
      classical
      rcases bad with rfl|z
      · simp [checkedBbsSign]
      · simp [checkedBbsSign,z]
    simp only [refuse,flag,decide_eq_true_eq,ite_eq_left bad,map_pure]
    exact EvalDistEq.rfl
  · obtain ⟨ne,den⟩ := not_or.mp bad
    obtain ⟨ok,sig⟩ := checkedBbsSign_success g dom x e M key ne den nz
    simp only [ok,flag,decide_eq_true_eq,ite_eq_right bad,map_bind,map_pure]
    change (next ((x + e)⁻¹ • Bm g dom M) e >>= pure ∘ some) =ᵈ _
    rw [← map_eq_bind_pure_comp]
    exact (eq _ e ne sig).map some

end DeviceBinding.BbsDraw
