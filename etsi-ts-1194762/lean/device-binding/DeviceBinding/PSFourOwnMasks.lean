-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnRegistration
import DeviceBinding.PSDatePmDirect

/-! # PM mask policies for the PS-only fixture

The policy is chosen publicly before each test. The direct mask
sampler is an ideal algebraic alternative. Both use the same verifier. -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal
variable (p : Provision)
local notation "core" => scalar p

noncomputable def tapes (direct : Bool) : ProbComp (core).Tape :=
  if direct then (core).directTapes le_rfl else (core).tapes

noncomputable def maskCost (direct : Bool) : ℝ≥0∞ :=
  if direct then 0 else (blsOrder : ℝ≥0∞)⁻¹

theorem mask_budget (direct : Bool) :
    Pr{let t ← tapes p direct}[(core).keep t.mask ≠ true] ≤ maskCost direct := by
  cases direct with
  | true =>
    apply le_of_eq
    apply prEvent_eq_zero_of_forall_mem_support
    intro t ht bad
    exact bad ((core).direct_support le_rfl p.scope ht)
  | false =>
    have re : (fun t : (core).Tape => t.mask) <$> (core).tapes =ᵈ
        ($ᵗ Pseudonym.Openings BLSScalar 1) := by
      simp only [PSDatePm.Config.tapes,map_bind,map_pure,bind_pure]
      exact EvalDistEq.bind_const _ _
    let T := (LinearMap.fst BLSScalar BLSScalar BLSScalar).comp
      (LinearMap.proj (R := BLSScalar) (φ := fun _ : Fin 1 => BLSScalar × BLSScalar) 0)
    let witness : Pseudonym.Openings BLSScalar 1 := fun _ => (1,0)
    have ne : T witness ≠ 0 := one_ne_zero
    have budget : Pr{let b ← $ᵗ Pseudonym.Openings BLSScalar 1}[
        (core).keep b ≠ true] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
      refine (prEvent_mono _ _ (fun b => T b = 0) (fun b fail => ?_)).trans ?_
      · change (b 0).1 = 0
        by_contra hb
        apply fail
        apply decide_eq_true
        simpa [PSDatePm.Config.second,scalar] using smul_ne_zero hb p.scope
      · simpa only [ZMod.card] using Pseudonym.uniform_linear_fiber_le T witness ne 0
    rw [← re.prEvent_eq,prEvent_map] at budget
    exact budget

end DeviceBinding.PSFour.Typed.Six
