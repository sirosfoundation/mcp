-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDateCell
import DeviceBinding.BbsDateSampleLoss

/-! # The wallet before preparing the common commitments

Reject identity commitments, then make one actual attempt. The only
draws here are uniform field draws, the two full logical challenge words
and the DATE tape. No preselection on response validity is used. -/

namespace DeviceBinding.BbsDate.Config.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
    (w : Witness BLSScalar BlsG1 U N)
abbrev Result (L N : ℕ) (Msg : Type) := Output L N Msg × Table

open Classical in
noncomputable def launch (σ : Table) (r : Coins N) : ProbComp (Result L N Msg) :=
  if ∀ i, p.actual w r i ≠ 0 then
    (p.install (p.actual w r)).run (opened w r) σ
  else pure (none, σ)

noncomputable def wallet (σ : Table) : ProbComp (Result L N Msg) :=
  ($ᵗ (Coins N)) >>= p.launch w σ

noncomputable def allowance (U N : ℕ) : ℝ≥0∞ :=
  (N : ℝ≥0∞) / blsOrder + bbsFirstAttemptLoss U N

theorem abort_bound (x : BLSScalar) (ok : p.Eligible w x) :
    Pr{let z ← p.wallet w (fun _ => none)}[z.1 = none] ≤ allowance U N := by
  classical
  unfold wallet
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun r => ¬ ∀ i, p.actual w r i ≠ 0) _ (ε := bbsFirstAttemptLoss U N) ?_).trans
    (add_le_add (p.identities_le w) le_rfl)
  intro r _ nz
  rw [launch,ite_eq_left (not_not.mp nz)]
  exact (p.install (p.actual w r)).reject _ x (p.reblind w x ok r) (not_not.mp nz)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "S" => setting (C.ports pair) C.check

def Reverified (z : Result L N Msg) : Prop :=
  ∃ o, z.1 = some o ∧ (S).accepts o o.2 = true ∧
       ∀ i, z.2 ((S).hashOf i o) = some (o.2 i)

variable (reg : ∀ v, (p.install v).Registered)
include reg

theorem wallet_ok (x : BLSScalar) (ok : p.Eligible w x)
    (σ : Table) {z : Result L N Msg} (h : z ∈ support (p.wallet w σ)) :
    (∀ j a, σ j = some a → z.2 j = some a) ∧ (z.1 ≠ none → Reverified (C := C) pair z) := by
  classical
  rw [wallet,mem_support_bind_iff] at h
  obtain ⟨r,_,hz⟩ := h
  unfold launch at hz
  split at hz
  next _ =>
    obtain ⟨old,verify⟩ := (p.install (p.actual w r)).run_support _ (reg _)
      (p.reblind w x ok r) pair σ hz
    refine ⟨old,fun present => ?_⟩
    obtain ⟨o,ho⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr present)
    exact ⟨o,ho,(verify o ho).1,(verify o ho).2.1⟩
  next _ =>
    rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact ⟨fun _ _ h => h,fun no => (no rfl).elim⟩

theorem completeness (x : BLSScalar) (ok : p.Eligible w x) :
    Pr{let z ← p.wallet w (fun _ => none)}[¬ Reverified (C := C) pair z] ≤ allowance U N := by
  refine (prEvent_mono_of_support _ _ _ ?_).trans (p.abort_bound w x ok)
  intro z hz h
  exact not_not.mp (mt (p.wallet_ok w pair reg x ok _ hz).2 h)

end DeviceBinding.BbsDate.Config.Single
