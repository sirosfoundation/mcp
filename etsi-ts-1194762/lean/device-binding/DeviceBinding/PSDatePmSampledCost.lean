-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmSampledCap
import Star.Table.Core

/-! # Exact original law and unconditional calls on mixed honest tapes

This includes the original execution on every path. The unit is a
complete second-stage run, not time or elementary oracle work. -/

namespace DeviceBinding.PSDatePm.Config
open PSDate (Holder)
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg GT Nonce : Type} (C : Config L N D k Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (M : Fin L → Msg) (pack : Nonce → PluginNonce)
    (digest : BindingDigest) (tape : C.Tape)

local notation "H" => Address GT L N D
local notation "Out" => Family.Decorated 2 (Packet L N D k Msg)
local notation "X" => C.pair e
local notation "J" => C.toConfig.signer e base


open ENNReal Rewinding MeasureTheory
variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
    [Fintype Nonce] [Inhabited Msg] [DecidableEq Msg]
    (inj : Function.Injective (fun n => (pack n).val))
local notation "enc" => (fun n => Subtype.val (pack n))
local notation "A" => fun t => C.issueAndPresent e cyclic M pack digest t
local notation "Trial" => fun t => Pair.onlineOriginal X J ((A) t)
local notation "Earn" => fun t => Pair.onlineRetained X J ((A) t) 3

include inj
theorem tape_cost (μ : ProbComp C.Tape) :
    ((fun z => z.1.1) <$> (μ >>= (Earn)) =ᵈ μ >>= (Trial)) ∧
    expRuns (μ >>= (Earn)) ≤ 7 := by
  constructor
  · rw [map_bind]
    apply EvalDistEq.bind_right
    intro t
    obtain ⟨s,a,b⟩ := C.callBounds e cyclic M pack digest t
    exact (C.recovery e base enc ((A) t) 0 3 1 s inj a b).1
  · let : MeasurableSpace C.Tape := ⊤
    rw [expRuns_eq_expectedCalls,expectedCalls_bind]
    refine (lintegral_mono (g := fun _ => (7 : ℝ≥0∞)) ?_).trans (by simp)
    intro t
    obtain ⟨s,a,b⟩ := C.callBounds e cyclic M pack digest t
    have hc := (C.recovery e base enc ((A) t) 0 3 1 s inj a b).2.2
    change expectedCalls ((Earn) t) ≤ 7
    rw [← expRuns_eq_expectedCalls]
    norm_num at hc
    exact hc

end DeviceBinding.PSDatePm.Config
