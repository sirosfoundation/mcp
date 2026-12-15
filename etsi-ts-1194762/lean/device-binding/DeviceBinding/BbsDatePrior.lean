-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDateGuarded
import DeviceBinding.BbsDateWallet

/-! # Prior-table simulation and direct two-credential comparison

The simulator receives the statement and one valid auxiliary pair. It
generates all commitments to zero and never overwrites an old answer.
The concrete client uses independent uniform blindings, a public identity
test and a single raw attempt. Both table reads survive post-read aborts. -/

namespace DeviceBinding.BbsDate.Config.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal MeasureTheory
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
    (w : Witness BLSScalar BlsG1 U N)
local notation "Trial" => Result L N Msg

open Classical in
noncomputable def launchSim (t : IssuerSample BlsG1) (σ : Table) (v : Points N) :
    ProbComp Trial :=
  if ∀ i, v i ≠ 0 then (p.install v).withPrior t σ else pure (none, σ)

noncomputable def publicWallet (t : IssuerSample BlsG1) (σ : Table) : ProbComp Trial :=
  (dummy (C := C) <$> ($ᵗ (Coins N))) >>= p.launchSim t σ

theorem uncached (x : BLSScalar) (ok : p.Eligible w x)
    (t : IssuerSample BlsG1) (ht : t.Valid x) (σ : Table) (r : Coins N)
    (clear : p.Clear σ (p.actual w r C.date.position)) :
    p.launch w σ r =ᵈ p.launchSim t σ (p.actual w r) := by
  classical
  by_cases nz : ∀ i, p.actual w r i ≠ 0
  · rw [launch,launchSim,ite_eq_left nz,ite_eq_left nz]
    rw [(p.install (p.actual w r)).clear_eq σ t clear]
    exact (p.install (p.actual w r)).clear_simulation σ clear _ x (p.reblind w x ok r) t ht
  · rw [launch,launchSim,ite_eq_right nz,ite_eq_right nz]

theorem compare (σ : Table) {prior : Finset Addresses} (cover : p.Covers σ prior)
    (other : ProbComp Trial) (g : Coins N → ProbComp Trial)
    (law : other =ᵈ (($ᵗ (Coins N)) >>= g))
    (ok : ∀ r, p.Clear σ (p.actual w r C.date.position) → p.launch w σ r =ᵈ g r) :
    Credential.Session.tv (p.wallet w σ) other ≤ (prior.card : ℝ≥0∞) / blsOrder := by
  let : MeasurableSpace (Coins N) := ⊤
  let : MeasurableSpace Trial := ⊤
  let bad : Set (Coins N) := {r | ¬ p.Clear σ (p.actual w r C.date.position)}
  unfold Credential.Session.tv wallet
  rw [measureETVDist_congr EvalDistEq.rfl law]
  refine (measureETVDist_bind_bind_le_of_bad ($ᵗ (Coins N)) (p.launch w σ) g
    Measurable.of_discrete Measurable.of_discrete (bad := bad) MeasurableSet.of_discrete
    0 (ae_of_all _ fun r hr => ?_)).trans ?_
  · rw [measureETVDist_congr (ok r (not_not.mp hr)) EvalDistEq.rfl, measureETVDist_self]
  · rw [zero_mul,add_zero,← prEvent_eq_evalDist ($ᵗ (Coins N))
      (fun r => ¬ p.Clear σ (p.actual w r C.date.position)) Measurable.of_discrete]
    exact p.prior_le w σ cover

theorem privacy (x : BLSScalar) (ok : p.Eligible w x)
    (t : IssuerSample BlsG1) (ht : t.Valid x)
    (σ : Table) {prior : Finset Addresses} (cover : p.Covers σ prior) :
    Credential.Session.tv (p.wallet w σ) (p.publicWallet t σ) ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  refine p.compare w σ cover _ (fun r => p.launchSim t σ (p.actual w r)) ?_
    (p.uncached w x ok t ht σ)
  have he := (p.commitment_hiding w).symm.bind_left (p.launchSim t σ)
  unfold publicWallet
  rw [bind_map_left]
  simpa only [bind_map_left] using he

theorem shift (u : Witness BLSScalar BlsG1 U N) :
    ∃ e : Coins N ≃ Coins N, ∀ r, p.actual u (e r) = p.actual w r := by
  let T := Equiv.ofBijective (fun a : BLSScalar => a • C.pg.Y1) p.cyclic
  let d := fun i => w.messages (p.stmt.indices i) • C.pg.Y0 - u.messages (p.stmt.indices i) • C.pg.Y0
  refine ⟨Equiv.piCongrRight fun i => Equiv.addLeft (T.symm (d i)),fun r => ?_⟩
  funext i
  change u.messages (p.stmt.indices i) • C.pg.Y0 +
    (T.symm (d i) + r i) • C.pg.Y1 = _ + r i • C.pg.Y1
  have he : T.symm (d i) • C.pg.Y1 = d i := T.apply_symm_apply _
  rw [add_smul,he,← add_assoc]
  simp [d,sub_eq_add_neg,add_comm,add_left_comm]

theorem twoCredentials (x : BLSScalar) (ok : p.Eligible w x)
    (u : Witness BLSScalar BlsG1 U N) (ok' : p.Eligible u x)
    (σ : Table) {prior : Finset Addresses} (cover : p.Covers σ prior) :
    Credential.Session.tv (p.wallet w σ) (p.wallet u σ) ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  obtain ⟨e,align⟩ := p.shift w u
  refine p.compare w σ cover _ (fun r => p.launch u σ (e r)) ?_ ?_
  · have eq := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).bind_left
      (p.launch u σ)
    rw [bind_map_left] at eq
    exact eq.symm
  · intro r hr
    let t : IssuerSample BlsG1 := ⟨⟨w.A,ok.issued.A_nonzero⟩,x • w.A⟩
    refine (p.uncached w x ok t rfl σ r hr).trans ?_
    rw [← align r]
    exact (p.uncached u x ok' t rfl σ (e r) (by rwa [align])).symm

end DeviceBinding.BbsDate.Config.Single
