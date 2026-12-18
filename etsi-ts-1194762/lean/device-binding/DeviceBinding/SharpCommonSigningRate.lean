-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCommonRelease

/-! A continuation with constant success probability on issued pairs
and zero on refusals. Average both independent signing coins before
the continuation, including the second request after a refusal. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {Raw : Type} (p : Parameters) (d : Request)
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point

theorem after_both {A : Type} (setup : Setup p x)
    (left : Cleared p d policy i) (right : Cleared p d policy j)
    (next : BLSScalar → BLSScalar → ProbComp A) (test : A → Prop) (ε : ℝ≥0∞)
    (issued : ∀ e f a b, I e = some a → J f = some b →
      Pr{let z ← next e f}[test z] = ε)
    (refused : ∀ e f, I e = none ∨ J f = none →
      Pr{let z ← next e f}[test z] = 0) :
    Pr{let z ← (do let e ← $ᵗ BLSScalar; let f ← $ᵗ BLSScalar; next e f)}[test z] =
      (1 - fee) ^ 2 * ε := by
  classical
  obtain ⟨v,hv⟩ := left
  obtain ⟨u,hu⟩ := right
  let coins : ProbComp (BLSScalar × BLSScalar) := do
    let e ← $ᵗ BLSScalar
    let f ← $ᵗ BLSScalar
    pure (e,f)
  have pair : Pr{let c ← coins}[I c.1 ≠ none ∧ J c.2 ≠ none] = (1 - fee) ^ 2 := by
    have split := prEvent_bind_bind_and ($ᵗ BLSScalar) ($ᵗ BLSScalar)
      (fun e => ¬ I e = none) (fun f => ¬ J f = none)
    rw [prEvent_not_eq_one_sub,prEvent_not_eq_one_sub,
      issue_loss p d x policy i.raw i.point i.scalar v setup hv,
      issue_loss p d x policy j.raw j.point j.scalar u setup hu] at split
    simpa only [coins,prEvent_norm,pow_two,ne_eq] using split
  have regroup : (do let e ← $ᵗ BLSScalar; let f ← $ᵗ BLSScalar; next e f) =
      (coins >>= fun c => next c.1 c.2) := by simp only [coins,bind_assoc,pure_bind]
  rw [regroup,← pair,prEvent_bind_eq_tsum,prEvent_eq_tsum_ite,← ENNReal.tsum_mul_right]
  refine tsum_congr fun c => ?_
  by_cases stop : I c.1 = none ∨ J c.2 = none
  · rw [refused c.1 c.2 stop,ite_eq_right (fun h => (not_or.mpr h) stop),mul_zero,zero_mul]
  · obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (not_or.mp stop).1
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (not_or.mp stop).2
    rw [issued c.1 c.2 a b ha hb,ite_eq_left (not_or.mp stop)]

end DeviceBinding.SharpDate.Honest.Online.Common
