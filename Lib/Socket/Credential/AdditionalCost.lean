-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.AverageVariation
import Socket.Credential.ServiceReport

/-! A fixed genuine candidate can coincide with an independently sampled input only at the input's maximum atom. There is no independence requirement on the simulated candidate. -/

namespace Socket.Credential.Pair.Service.Supplement
open Star OracleComp OracleSpec ENNReal MeasureTheory
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Session
variable {A B : Type}

noncomputable def price (P : Prop) : ℝ≥0∞ := by
  classical
  exact if P then 1 else 0

theorem price_eq (p : ProbComp A) (f : A → Prop) :
    Session.average p (fun x => price (f x)) = Pr{let x ← p}[f x] := by
  classical
  let : MeasurableSpace A := ⊤
  rw [Session.average,lintegral_evalDist_eq_tsum,prEvent_eq_tsum_ite]
  refine tsum_congr fun x => ?_
  by_cases h : f x <;> simp [price,h]

theorem distribute (p : ProbComp A) (g : A → ProbComp B) (f : B → Prop) :
    Pr{let y ← p >>= g}[f y] = Session.average p (fun x => Pr{let y ← g x}[f y]) := by
  let : MeasurableSpace A := ⊤
  rw [Session.average,lintegral_evalDist_eq_tsum,prEvent_bind_eq_tsum]

theorem avgAdd (p : ProbComp A) (f g : A → ℝ≥0∞) :
    Session.average p (fun a => f a + g a) = Session.average p f + Session.average p g := by
  let : MeasurableSpace A := ⊤
  simp only [Session.average,lintegral_evalDist_eq_tsum,mul_add,tsum_add]

theorem avgConst (p : ProbComp A) (v : ℝ≥0∞) :
    Session.average p (fun _ => v) = v := by
  let : MeasurableSpace A := ⊤
  simp [Session.average]

theorem collision (d : ProbComp A) (q : ProbComp B) (v : B → Option A)
    (η : ℝ≥0∞) (atom : ∀ a, Pr{let x ← d}[x = a] ≤ η) :
    Session.average d (fun m => Pr{let b ← q}[v b = some m]) ≤ η := by
  refine le_trans (le_of_eq ?_) (average_le q
    (fun b => Session.average d (fun m => price (v b = some m))) ?_)
  · simp_rw [← price_eq]
    exact underSwap d q (fun m b => price (v b = some m))
  · intro b _
    rw [price_eq]
    cases v b with
    | none => simp
    | some a =>
      exact (prEvent_mono _ _ _ (fun m h => (Option.some.inj h).symm)).trans (atom a)

end Socket.Credential.Pair.Service.Supplement
