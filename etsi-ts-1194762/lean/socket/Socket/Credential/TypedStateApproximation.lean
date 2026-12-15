-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedConditionalRecovery

/-! # One price for approximating the pre-nonce state

The real experiment and the forger keep the actual issuer. In
the binding and local games use one common approximation to the
joint setup, public issuer key, returned wallet state and nonce.
The change is made before taking any union over the proof roles. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

abbrev Simulator := Params d → ProbComp (Visible d i p)

variable (sim : Simulator d i p) (e : FamilyAt d i p)
local notation "m" => d.point.whole
local notation "wp" => (Composite.program (writer d i p))
local notation "cer" => (ceremony d.point.methods)
local notation "real" => (draw d i p)

noncomputable def stateCost :=
  Independent.distance
    (Conditional.start (k := cer) d.c real)
    (Conditional.start (k := cer) d.c sim)

theorem conditional_bound (η : ℝ≥0∞)
    (good : ∀ h, Independent.distance (real h) (sim h) ≤ η) :
    stateCost d i p sim ≤ η := by
  let next := fun (f : Simulator d i p) (u : d.U) (a : Parameters (Slots d.S₀ d.S)) =>
    (fun t => (u,a,t)) <$> f (u,a)
  let stage := fun (f : Simulator d i p) u =>
    packages ((cer).params u) >>= next f u
  have H := distance_bind d.c.setup d.c.setup (stage real) (stage sim)
    (le_of_eq (distance_self _)) (b := η) (by
      intro u
      have K := distance_bind (packages ((cer).params u)) (packages ((cer).params u))
        (next real u) (next sim u) (le_of_eq (distance_self _)) (b := η)
        (fun a => (distance_map _ _ _).trans (good (u,a)))
      rwa [zero_add] at K)
  rw [zero_add] at H
  simp only [stateCost,Conditional.start,stage,next,map_eq_bind_pure_comp,Function.comp_def] at H ⊢
  exact H

theorem once :
    PrefixView.readerLoss d i p (reader d i p e) ≤
      Pr{let z ← Conditional.actual m d.c wp sim e}[
        Selected.accepts m wp z.1 ∧ ¬ succeeds m d.c wp z] +
      stateCost d i p sim := by
  rw [PrefixView.readerLoss,← prEvent_map,(public_law d i p e).prEvent_eq,prEvent_map]
  let : MeasurableSpace (Joint d i p) := ⊤
  refine (prEvent_mono _ _ _ (bad d i p)).trans ?_
  refine (prEvent_le_prEvent_add_measureETVDist _ (Conditional.actual m d.c wp sim e) _ Measurable.of_discrete).trans ?_
  exact add_le_add le_rfl (Session.postprocess _ _ (fun x =>
    Sigma.mk (β := fun z : Transcript d i p => Readings (active m wp z) d.R) x <$>
      packages (fun j => e j x)))

noncomputable def simulatedBinder := Conditional.binding m wp sim e

theorem charged (loss : d.point.Index → ℝ≥0∞)
    (bounds : ∀ j, Pr{let z ← Conditional.localRun m d.c wp sim j (e j)}[
      missed m d.c wp j z] ≤ loss j) :
    PrefixView.readerLoss d i p (reader d i p e) ≤
      (∑ j, loss j) + d.point.breaks (simulatedBinder d i p sim e) +
        stateCost d i p sim :=
  (once d i p sim e).trans
    (add_le_add (Conditional.aggregate m d.c wp sim e loss bounds) le_rfl)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole
