-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmFresh

/-! # Privacy from a covered cache and one shared reblinding

The mathematical simulator declines a preparation which names
an occupied cell. The real wallet never declines for this reason.
A cover of m relevant cells costs m/r once across all three slots. -/

namespace DeviceBinding.BbsDatePm.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {L N U k : ℕ} {Msg : Type} (C : Config L N k Msg)
  (p : C.toConfig.Single U) (w : Witness BLSScalar BlsG1 U N)
local notation "Mask" => Pseudonym.Openings BLSScalar k
local notation "PairView" => BbsDate.Decorated (BbsDate.Packet L N Msg)
local notation "Triple" => Decorated (Packet L N k Msg)
open BbsDate.Config.Single
local notation "Coins₂" => BbsDate.Config.Single.Coins N
local notation "Result₃" => View L N k Msg
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "B" => BbsDate.setting (C.toConfig.ports e) C.toConfig.check
local notation "V" => setting (C.ports e) C.check

variable (h : 1 ≤ k) (direct : Bool)
local notation "PairResult" => BbsDate.Config.Single.Result L N Msg

open MeasureTheory

open Classical in
noncomputable def guarded (aux : IssuerSample BlsG1) (ny : BlsG1)
    (τ : State) (v : Points N) : ProbComp Result₃ :=
  if C.Clear p τ v then C.simPrepared p h direct aux ny τ v else pure (none,τ)

noncomputable def simulator (aux : IssuerSample BlsG1) (ny : BlsG1) (τ : State) :
    ProbComp Result₃ :=
  (dummy (C := C.toConfig) <$> ($ᵗ Coins₂)) >>= C.guarded p h direct aux ny τ

theorem compare (τ : State) {prior : Finset Addresses} (cover : C.Covers p τ prior)
    (other : ProbComp Result₃) (g : Coins₂ → ProbComp Result₃)
    (law : other =ᵈ (($ᵗ Coins₂) >>= g))
    (ok : ∀ r, C.Clear p τ (p.actual w r) → C.launchAll p w h direct τ r =ᵈ g r) :
    Credential.Session.tv (C.attempt p w (C.sampler h direct) τ) other ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  let : MeasurableSpace (Coins N) := ⊤
  let : MeasurableSpace (View L N k Msg) := ⊤
  let bad : Set (Coins N) := {r | ¬ C.Clear p τ (p.actual w r)}
  rw [C.unroll p w h direct]
  unfold Credential.Session.tv
  rw [measureETVDist_congr EvalDistEq.rfl law]
  refine (measureETVDist_bind_bind_le_of_bad ($ᵗ (Coins N)) (C.launchAll p w h direct τ) g
    Measurable.of_discrete Measurable.of_discrete (bad := bad) MeasurableSet.of_discrete
    0 (ae_of_all _ fun r hr => ?_)).trans ?_
  · rw [measureETVDist_congr (ok r (not_not.mp hr)) EvalDistEq.rfl, measureETVDist_self]
  · rw [zero_mul,add_zero,← prEvent_eq_evalDist ($ᵗ (Coins N))
      (fun r => ¬ C.Clear p τ (p.actual w r)) Measurable.of_discrete]
    exact C.prior_le p w h τ cover

theorem privacy (x : BLSScalar) (ok : p.Eligible w x) (seed : C.ValidSeed p w)
    (t : IssuerSample BlsG1) (ht : t.Valid x)
    (τ : State) {prior : Finset Addresses} (cover : C.Covers p τ prior) :
    Credential.Session.tv (C.attempt p w (C.sampler h direct) τ)
        (C.simulator p h direct t (C.nym p w) τ) ≤ (prior.card : ℝ≥0∞) / blsOrder := by
  let g := C.guarded p h direct t (C.nym p w) τ
  refine C.compare p w h direct τ cover _ (fun r => g (p.actual w r)) ?_ ?_
  · have H := (p.commitment_hiding w).symm.bind_left g
    rw [bind_map_left,bind_map_left] at H
    rw [simulator,bind_map_left]
    exact H
  · intro r hr
    unfold g guarded
    rw [ite_eq_left hr]
    exact C.fresh p w h direct x ok seed t ht τ r hr

theorem twoCredentials (x : BLSScalar) (ok : p.Eligible w x) (seed : C.ValidSeed p w)
    (u : Witness BLSScalar BlsG1 U N) (ok' : p.Eligible u x) (seed' : C.ValidSeed p u)
    (ny : C.nym p w = C.nym p u)
    (τ : State) {prior : Finset Addresses} (cover : C.Covers p τ prior) :
    Credential.Session.tv (C.attempt p w (C.sampler h direct) τ)
        (C.attempt p u (C.sampler h direct) τ) ≤ (prior.card : ℝ≥0∞) / blsOrder := by
  obtain ⟨f,align⟩ := p.shift w u
  refine C.compare p w h direct τ cover _ (fun r => C.launchAll p u h direct τ (f r)) ?_ ?_
  · have E := (SampleableType.map_uniformSample_evalDistEq_of_bijective f.bijective).bind_left
      (C.launchAll p u h direct τ)
    rw [bind_map_left] at E
    rw [unroll]
    exact E.symm
  · intro r hr
    let t : IssuerSample BlsG1 := ⟨⟨w.A,ok.issued.A_nonzero⟩,x • w.A⟩
    refine (C.fresh p w h direct x ok seed t rfl τ r hr).trans ?_
    rw [← align r,ny]
    exact (C.fresh p u h direct x ok' seed' t rfl τ (f r) (by rwa [align])).symm

end DeviceBinding.BbsDatePm.Config
