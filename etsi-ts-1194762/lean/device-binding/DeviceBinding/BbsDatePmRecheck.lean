-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmStep

/-! # Verification in the exact final table, even after prior reads -/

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

theorem readPm (σ : Cache ByteArray FieldWord) (x : ByteArray)
    {z : FieldWord × Cache ByteArray FieldWord}
    (h : z ∈ support ((roStep x).run σ)) :
    z.2 x = some z.1 ∧ (∀ j v, σ j = some v → z.2 j = some v) ∧
    ∀ j, j ≠ x → z.2 j = σ j := by
  cases h₀ : σ x with
  | none =>
    rw [roStep_run_fresh _ _ h₀,support_map] at h
    obtain ⟨a,_,rfl⟩ := h
    refine ⟨Function.update_self _ _ _,?_,fun _ hn => Function.update_of_ne hn _ _⟩
    intro j b hb
    have ne : j ≠ x := fun e => by rw [e,h₀] at hb; cases hb
    exact (Function.update_of_ne ne _ _).trans hb
  | some a =>
    rw [Derived.roStep_run_cached _ _ h₀,support_pure,Set.mem_singleton_iff] at h
    subst z
    exact ⟨h₀,fun _ _ h => h,fun _ _ => rfl⟩

def Verified (z : Result₃) : Prop :=
  ∃ a, z.1 = some a ∧ (V).accepts a a.2 = true ∧
       ∀ i, cache z.2 ((V).hashOf i a) = some (a.2 i)

theorem step_ok (o : PairView) (mask : Mask) (τ : State)
    (ok : C.ValidSeed p w) (al : C.Aligned p w o)
    (pass : (B).accepts o o.2 = true)
    (old : ∀ i, τ.1 ((B).hashOf i o) = some (o.2 i))
    {z : Result₃} (hz : z ∈ support (C.pmAt p w o mask τ)) :
    (∀ i v, cache τ i = some v → cache z.2 i = some v) ∧
    (C.keep mask = true → C.Verified e z) ∧
    (C.keep mask ≠ true → z = (none, τ)) := by
  unfold pmAt at hz
  split at hz
  next good =>
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
    obtain ⟨q,hq,rfl⟩ := hz
    obtain ⟨look,prior,_⟩ := readPm _ _ hq
    refine ⟨preserves _ _ (fun _ _ h => h) prior,fun _ => ?_,fun h => (h good).elim⟩
    refine ⟨_,rfl,C.passes p w o mask e ok al pass good q.1,?_⟩
    have H := C.readback p w o mask e ok al q.1
    intro i
    fin_cases i
    · exact (congrArg (cache _) (H.1 0)).trans ((mapped _ _).trans (old 0))
    · exact (congrArg (cache _) (H.1 1)).trans ((mapped _ _).trans (old 1))
    · exact (congrArg (cache _) H.2).trans look
  next bad =>
    rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact ⟨fun _ _ h => h,fun h => (bad h).elim,fun _ => rfl⟩

end DeviceBinding.BbsDatePm.Config
