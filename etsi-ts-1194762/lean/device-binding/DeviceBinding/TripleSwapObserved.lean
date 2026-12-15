-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.TripleSwapModel

namespace DeviceBinding.TripleProfile.Swap
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal AnonymousEnrollment
open DateComparison.Six (Record Points VectorKey)
open BbsDatePm.Config (cache empty)
open Session.Replacement
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

open BbsDate.Config.Single (opened)
variable (p : Parameters) (n : Nonce) (M : Record) (a : BlsG1) (c : BLSScalar)
local notation "B" => left p n
local notation "P" => DatePm.Ordered.ps p
local notation "S" => template p n M
local notation "W" => DatePm.Ordered.witness p n M a c
local notation "Q" => pluginNonce p n
local notation "R" => recipe p (M 0) (visibleNym p M)
local notation "V" => BbsDate.Config.Single.actual S W
open TripleReplay
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "F" => BbsDatePm.setting (BbsDatePm.Config.ports B e) (BbsDatePm.Config.check B)

theorem reobserve (attempt : ProbComp Old) (full : ProbComp Front)
    (h : part extract attempt full) :
    part project ((fun z => some (n,z)) <$> recorded F
      ((fun z => (z.1,cache z.2)) <$> attempt)) full := by
  intro t
  refine le_trans ?_ (h t)
  rw [prEvent_map]
  let g := fun z : Old => (z.1,cache z.2)
  let law : (Prod.fst <$> recorded F (g <$> attempt)) =ᵈ (g <$> attempt) := by
    unfold recorded
    simp only [map_bind,map_pure]
    refine EvalDistEq.trans (EvalDistEq.bind_right _ (fun z =>
      EvalDistEq.bind_const (replay F z) (pure z))) ?_
    rw [bind_pure]
  let test := fun z : TripleReplay.Result BbsDatePm.Addresses
      (BbsDatePm.Packet 6 2 2 BLSScalar) => ∃ a, extract (z.1,empty) = some a ∧ t a
  have E := law.prEvent_eq test
  rw [prEvent_map,prEvent_map] at E
  exact E.le

theorem observed :
    part project (bObserver p M (pure n) e) (real P p.cyclic M Q) := by
  unfold bObserver signBbs BbsDraw.issue
  rw [map_bind]
  refine ignoreDraw _ _ _ _ fun c => ?_
  cases checkedBbsSign p.gen p.domain p.x c M with
  | none => exact erase _ _ _ rfl
  | some z =>
    obtain ⟨a,y⟩ := z
    simp only [map_bind,map_pure,afterBbs,pure_bind]
    have H := reobserve p n e _ _ (realSource p n M a y)
    rw [bind_map_left]
    rw [map_eq_bind_pure_comp] at H
    exact H

theorem modeled (shown : BLSScalar) (ny : BlsG1) (aux : IssuerSample BlsG1) :
    part project (BbsDraw.model (bModel p (pure n) e shown ny aux))
      (model P p.cyclic Q ny) := by
  unfold BbsDraw.model
  refine ignoreDraw _ _ _ _ fun stop => ?_
  split
  · exact erase _ _ _ rfl
  · simp only [bModel,pure_bind,Functor.map_map]
    exact reobserve p n e _ _ (fakeSource p n shown ny aux)

noncomputable def fee : ℝ≥0∞ :=
  2 / (blsOrder : ℝ≥0∞) + (BbsDate.Config.Single.allowance 5 2 + (blsOrder : ℝ≥0∞)⁻¹)

theorem absent (ready : (P).Ready M) (num : Bm p.gen p.domain M ≠ 0) :
    Pr{let z ← bObserver p M (pure n) e}[project z = none] ≤ fee := by
  have H := bbs_first p M (pure n) e ready num
  rw [bObserver,prEvent_map]
  refine (prEvent_mono_of_support _ _ _ ?_).trans H
  intro z hz miss ok
  simp only [signBbs,BbsDraw.issue,mem_support_bind_iff] at hz
  obtain ⟨c,_,hz⟩ := hz
  split at hz
  · rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact ok
  · simp only [afterBbs,pure_bind,recorded,mem_support_bind_iff,support_map,
      support_pure,Set.mem_singleton_iff,Set.mem_image] at hz
    obtain ⟨_,⟨_,⟨u,_,v,hv,rfl⟩,rfl⟩,rfl⟩ := hz
    cases hu : u.1 with
    | none =>
      simp only [replay,hu,support_pure,Set.mem_singleton_iff] at hv
      subst v
      exact nomatch ok.2.2.2
    | some o =>
      simp [project,BbsDraw.observe,hu] at miss

theorem price : fee ≤ (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  unfold fee
  exact DatePm.six 2 (by decide)

end DeviceBinding.TripleProfile.Swap
