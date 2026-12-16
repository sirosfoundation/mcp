-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedRetryLaw
import Socket.Credential.OrderedSession
import Socket.Proofs.Priv.Perfect

/-! # Exact adaptive privacy for the occupied-cell regression

The held Boolean is fixed throughout. Each turn uses a fresh mask.
The request selects whether the verifier makes its extra read.
The public model works on every table, including those left by a refusal.
-/

namespace Socket.Credential.OrderedProbe
open OracleComp OracleSpec FiniteProbe ENNReal MeasureTheory Ordered.Repeated
set_option maxHeartbeats 1500000

def plan : Plan Bool Bool Key Bool Reply where
  order _ := schedule
  check := observer

def wallet : Wallet Bool Bool Unit Bool Key Bool Reply where
  prep m _ := do
    let r ← liftComp ($ᵗ Bool) (unifSpec + (Key →ₒ Bool))
    pure (some (masked m r,()))
  prove _ := prover

def sampler : Simulator Bool Bool Key Bool Reply where
  prep _ σ := (fun v => Ordered.expose (initial v σ)) <$> ($ᵗ Bool : ProbComp Bool)
  model _ := model
  retained := by
    intro _ σ z h
    rw [support_map] at h
    obtain ⟨_,_,rfl⟩ := h
    exact fun _ _ e => e
  keep _ := by
    intro i x σ z h
    exact LocalCache.real_extends (prover i () x) σ h

theorem start_law (m extra : Bool) (σ : Table) :
    wallet.start m extra σ =
      (fun r => initial (masked m r) σ) <$> ($ᵗ Bool : ProbComp Bool) := by
  simp only [Wallet.start,wallet,simulateQ_bind,StateT.run_bind,roImpl_liftComp,
    simulateQ_pure,StateT.run_pure,map_eq_bind_pure_comp]
  rfl

/-- This is the same kernel as in `after_refusal` and `after_release`,
with the two fields of the report regrouped for the session handler. -/
theorem call_law (m extra : Bool) (σ : Table) :
    held plan wallet m extra σ = splitReport <$> call m extra σ := by
  simp only [held,start_law,call,trial,Ordered.real_law,bind_map_left,pure_bind]
  rfl

theorem prepare (m extra : Bool) (σ : Table) :
    Ordered.expose <$> wallet.start m extra σ =ᵈ sampler.prep extra σ := by
  have h : Function.Bijective (masked m) := by
    cases m
    · exact Function.bijective_id
    · exact Equiv.boolNot.bijective
  have e := (SampleableType.map_uniformSample_evalDistEq_of_bijective h).map
    (fun v => Ordered.expose (initial v σ))
  rw [Functor.map_map] at e
  rw [start_law,Functor.map_map]
  exact e

theorem zero_bill (m extra : Bool) (σ : Table) :
    Bill plan wallet m sampler extra σ 0 := by
  refine uniform_bill plan wallet m sampler extra σ 0 (fun _ => 0) ?_ ?_
  · intro past i _ x w τ _ _
    cases w
    exact (Session.same _).le
  · let : MeasurableSpace Visible := ⊤
    have eq : Session.tv (Ordered.expose <$> wallet.start m extra σ) (sampler.prep extra σ) = 0 := by
      rw [Session.tv, measureETVDist_congr (prepare m extra σ) EvalDistEq.rfl, measureETVDist_self]
    simp [eq,plan,schedule]

/-- Every finite adaptive session has the public law, including refusals,
old replies, verifier decisions and all table snapshots. -/
theorem session {S : Type} (m : Bool)
    (rs : List (Session.Round S Key Bool Bool (Delivery Bool Reply Key Bool)))
    (s : S) (σ : Table) :
    Session.run (held plan wallet m) (rs.map Session.Round.step) s σ =ᵈ
      Session.run (sample plan sampler) (rs.map Session.Round.step) s σ := by
  apply Session.eq_of_zero
  refine (expected_bound plan wallet m sampler rs s σ (fun _ _ => 0) ?_).trans ?_
  · induction rs generalizing s σ with
    | nil => trivial
    | cons r rs ih =>
      simp only [List.map_cons,Session.OnPath]
      intro q _
      exact ⟨zero_bill _ _ _,fun _ _ => ih _ _⟩
  · induction rs generalizing s σ with
    | nil => exact le_rfl
    | cons r rs ih =>
      rw [List.map_cons,Session.expected]
      refine Session.average_le _ _ fun q _ => ?_
      rw [zero_add]
      exact Session.average_le _ _ fun _ _ => ih _ _

end Socket.Credential.OrderedProbe
