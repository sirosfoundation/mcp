-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmWallet

/-! # Failure and history of the BBS, DATE and PM wallet

A single extra allowance counts mask rejection. All three native
responses are recomputed by the verifier on the actual final table. -/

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


def empty : State := (fun _ => none,fun _ => none)
variable (reg : ∀ v, (p.install v).Registered) (x : BLSScalar) (ok : p.Eligible w x)
    (seed : C.ValidSeed p w)
include reg ok seed

theorem wallet_ok (masks : ProbComp Mask) (τ : State)
    {z : Result₃} (hz : z ∈ support (C.attempt p w masks τ)) :
    (∀ i a, cache τ i = some a → cache z.2 i = some a) ∧
    (z.1 ≠ none → C.Verified e z) := by
  simp only [attempt,mem_support_bind_iff] at hz
  obtain ⟨u,hu,m,_,hz⟩ := hz
  have H := C.finish_ok p w e reg x ok seed τ hu m hz
  exact ⟨H.1,H.2.2⟩

theorem bound (masks : ProbComp Mask) :
    Pr{let z ← C.attempt p w masks empty}[¬ C.Verified e z] ≤
      allowance U N + Pr{let m ← masks}[C.keep m ≠ true] := by
  unfold attempt
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun u => u.2.1 = none) _ (ε := Pr{let m ← masks}[C.keep m ≠ true]) ?_).trans
    (add_le_add ?_ le_rfl)
  · intro u hu somePair
    let f := C.finish p (opened w u.1) empty.2 u.2
    have eq := prEvent_bind_congr masks f pure (fun z => ¬ C.Verified e z)
      (fun m => C.keep m ≠ true) (by
        intro m
        by_cases good : C.keep m = true
        · rw [prEvent_pure]
          simp only [good,ne_eq,not_true_eq_false,ite_false]
          exact (prEvent_eq_zero_iff _ _).mpr fun z hz no =>
            no ((C.finish_ok p w e reg x ok seed empty hu m hz).2.1.mpr ⟨somePair,good⟩)
        · rw [prEvent_pure]
          simp only [ne_eq,good]
          exact prEvent_eq_one_of_forall_mem_support _ _ fun z hz yes =>
            good ((C.finish_ok p w e reg x ok seed empty hu m hz).2.1.mp yes).2)
    rw [bind_pure] at eq
    exact eq.le
  · have H := p.abort_bound w x ok
    rw [← forget C,prEvent_map] at H
    exact H

theorem completeness :
    Pr{let z ← C.attempt p w ($ᵗ Mask) empty}[¬ C.Verified e z] ≤
      allowance U N + (blsOrder : ℝ≥0∞)⁻¹ :=
  (C.bound p w e reg x ok seed _).trans (add_le_add le_rfl (C.abort_le p w seed))

end DeviceBinding.BbsDatePm.Config
