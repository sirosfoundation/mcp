-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1Adaptive

/-! # Accumulation of statistical distance along adaptive simulated histories -/

namespace DeviceBinding.AcceptedTranscript.G1.Adaptive

open G2 Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 900000

variable {S R Y Device : Type}

def scalarCount (prior : PriorAddresses) : Nat :=
  prior.bbs.card + prior.date.card + prior.nym.card

/-- Only the scalar payload count and device address count vary with history.
The fixed term also includes the signing retry cost of the prior-hit estimate. -/
noncomputable def callLoss (fixed : ℝ≥0∞) (scalars devices : Nat) : ℝ≥0∞ :=
  fixed + ((scalars : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹ + (devices : ℝ≥0∞) / ((p256Order - 5 : Nat) : ℝ≥0∞))

theorem callLoss_mono {a b : ℝ≥0∞} {s s' d d' : Nat}
    (fixed : a ≤ b) (hs : s ≤ s') (hd : d ≤ d') : callLoss a s d ≤ callLoss b s' d' := by
  unfold callLoss
  refine add_le_add fixed (add_le_add ?_ (ENNReal.div_le_div_right (by exact_mod_cast hd) _))
  gcongr

/-- Sum one charge per call. Each observer query is conservatively counted in
both projections. Only the simulated run adds entries for later estimates,
at most three scalar slots and the current bound on device candidate sets. -/
noncomputable def cumulativeLoss : List (Step S R Y Device) → Nat → Nat → ℝ≥0∞
  | [], _, _ => 0
  | step :: rest, scalars, devices =>
    callLoss step.fixedLoss (scalars + step.queries) (devices + step.queries) +
      cumulativeLoss rest (scalars + step.queries + 3) (devices + step.queries + step.maxSets)

/-- Adaptive composition on the entire record of requests, replies and tables.
Only reachable simulated branches need admissibility and table growth.
There is no independence hypothesis between requests. -/
theorem run_tv (real sim : Kernel R Y Device) (good : Step S R Y Device → R → Prop)
    (single : ∀ step r, good step r → ∀ table (prior : PriorAddresses), prior.Covers table →
      viewDistance (real r table) (sim r table) ≤ callLoss step.fixedLoss (scalarCount prior) prior.device.length)
    (growth : ∀ step r, good step r → ∀ table (prior : PriorAddresses), prior.Covers table →
      ∀ z ∈ support (sim r table), ∃ next : PriorAddresses, next.Covers z.2 ∧
        scalarCount next ≤ scalarCount prior + 3 ∧ next.device.length ≤ prior.device.length + step.maxSets)
    (steps : List (Step S R Y Device)) (state : S) (table : Table Device)
    (valid : OnPath sim good steps state table)
    (prior : PriorAddresses) (cover : prior.Covers table)
    (scalars devices : Nat) (hs : scalarCount prior ≤ scalars) (hd : prior.device.length ≤ devices) :
    viewDistance (run real steps state table) (run sim steps state table) ≤
      cumulativeLoss steps scalars devices := by
  induction steps generalizing state table prior scalars devices with
  | nil => simp only [run, viewDistance_same, cumulativeLoss, le_refl]
  | cons step rest ih =>
    simp only [run, cumulativeLoss]
    refine (continue_tv _ _ _ _ 0 _ (viewDistance_same _).le ?_).trans_eq (zero_add _)
    intro q hq
    obtain ⟨ok, future⟩ := valid q hq
    obtain ⟨before, covers, bS, bD⟩ := step.bounded.growth state table prior cover q hq
    have qs : scalarCount before ≤ scalars + step.queries := bS.trans (Nat.add_le_add_right hs _)
    have qd : before.device.length ≤ devices + step.queries := bD.trans (Nat.add_le_add_right hd _)
    have first := (single step q.1 ok q.2.2 before covers).trans (callLoss_mono le_rfl qs qd)
    refine continue_tv _ _ _ _ _ _ first ?_
    intro z hz
    obtain ⟨after, saved, aS, aD⟩ := growth step q.1 ok q.2.2 before covers z hz
    have tail := ih (step.observe q.2.1 q.1 z) z.2 (future z hz) after saved
      (scalars + step.queries + 3) (devices + step.queries + step.maxSets)
      (aS.trans (Nat.add_le_add_right qs _)) (aD.trans (Nat.add_le_add_right qd _))
    let prepend (t : Result S R Y Device) : Result S R Y Device := ((q,z) :: t.1, t.2)
    have full := (project_tv prepend _ _).trans tail
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp] at full
    exact full

end DeviceBinding.AcceptedTranscript.G1.Adaptive
