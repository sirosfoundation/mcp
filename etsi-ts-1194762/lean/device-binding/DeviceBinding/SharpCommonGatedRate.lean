-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestRegistration

/-! Average over a gate evaluated on the draw itself. The continuation
may depend on that draw, including all public registration parameters. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem gated_rate {A B : Type} (draw : ProbComp A) (next : A → ProbComp B)
    (eligible : A → Prop) (test : B → Prop) (value : ℝ≥0∞)
    (hit : ∀ a, eligible a → Pr{let z ← next a}[test z] = value)
    (miss : ∀ a, ¬ eligible a → Pr{let z ← next a}[test z] = 0) :
    Pr{let z ← draw >>= next}[test z] = Pr{let a ← draw}[eligible a] * value := by
  classical
  rw [prEvent_bind_eq_tsum,prEvent_eq_tsum_ite draw eligible,← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  by_cases h : eligible a
  · rw [hit a h,ite_eq_left h]
  · rw [miss a h,ite_eq_right h,mul_zero,zero_mul]

-- Match the local uniform instance used in the definition of keys.
noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

theorem keys_pos_iff (eligible : BLSScalarˣ → Prop) :
    0 < Pr{let k ← keys}[eligible k] ↔ ∃ k : BLSScalarˣ, eligible k := by
  rw [prEvent_pos_iff]
  constructor
  · rintro ⟨k,_,ok⟩
    exact ⟨k,ok⟩
  · rintro ⟨k,ok⟩
    refine ⟨k,?_,ok⟩
    unfold keys
    exact mem_support_uniformSample _

end DeviceBinding.SharpDate.Honest.Online.Common
