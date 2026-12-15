-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDateSampleRun

/-! # Rejection in the single raw typed BBS and DATE program

The allowance is the existing first-attempt expression. Neither a
retry nor approximation of a uniform tape by a byte sampler is used. -/

namespace DeviceBinding.BbsDate.Config.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
  (w : Witness BLSScalar BlsG1 U N)
local notation "Tape" => AttemptTape BLSScalar U N
local notation "Board" => PSDate.Privacy.Board C.date

theorem zeroPair :
    Pr{let r ← $ᵗ (BLSScalar × BLSScalar)}[r.1 = 0 ∨ r.2 = 0] ≤ bbsRandomizerZeroLoss := by
  have hfst : Pr{let r ← $ᵗ (BLSScalar × BLSScalar)}[r.1 = 0] = (blsOrder : ℝ≥0∞)⁻¹ := by
    rw [SampleableType.prEvent_uniformSample_fst (β := BLSScalar) (fun x : BLSScalar => x = 0),
      SampleableType.prEvent_uniformSample_eq_singleton, ZMod.card]
  have hsnd : Pr{let r ← $ᵗ (BLSScalar × BLSScalar)}[r.2 = 0] = (blsOrder : ℝ≥0∞)⁻¹ :=
    (SampleableType.prEvent_uniformSample_equiv (Equiv.prodComm BLSScalar BLSScalar)
    (fun r => r.1 = 0)).trans hfst
  exact (prEvent_or_le _ _ _).trans_eq (by rw [hfst, hsnd, bbsRandomizerZeroLoss, div_eq_mul_inv, two_mul])


theorem finish_reject (σ : Table) (b : FieldWord) (d : RangeReturn)
    (u : Tape) (nz : u.1.1 ≠ 0 ∧ u.1.2 ≠ 0) :
    let r : Nonzero BLSScalar × Nonzero BLSScalar :=
      (⟨u.1.1,nz.1⟩,⟨u.1.2,nz.2⟩)
    (p.finish σ b (rawAttemptAtTape p.stmt w (scalarAnswer b) u) d).1 = none ↔
      ¬ ValidResponse p.stmt (first p.stmt w r u.2) (scalarAnswer b)
        (respond w r (scalarAnswer b) u.2) := by
  classical
  simp only [rawAttemptAtTape,dite_eq_left nz,finish]
  split <;> simp_all only [Option.map_some,Option.map_none,reduceCtorEq,not_true_eq_false,not_false_eq_true]

theorem reject (x : BLSScalar) (ok : p.Admitted w x)
    (commit : ∀ j, p.stmt.commitments j ≠ 0) :
    Pr{let z ← p.run w (fun _ => none)}[z.1 = none] ≤ bbsFirstAttemptLoss U N := by
  classical
  rw [(p.run_ideal w _ (fun _ => rfl) (fun _ => rfl)).prEvent_eq]
  unfold ideal
  rw [bbsFirstAttemptLoss,← add_assoc,add_comm bbsRandomizerZeroLoss,add_assoc]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun b => scalarAnswer b = 0)
    _ (ε := bbsRandomizerZeroLoss + bbsResponseZeroLoss U N) ?_).trans
      (add_le_add bbsChallenge_zero_le le_rfl)
  intro b _ nz
  rw [((rawAttemptAt_eager_eq p.stmt w (scalarAnswer b)).bind_left _).prEvent_eq,bind_map_left,
    SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc,pure_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun r : BLSScalar × BLSScalar => r.1 = 0 ∨ r.2 = 0)
    _ (ε := bbsResponseZeroLoss U N) ?_).trans (add_le_add zeroPair le_rfl)
  intro r _ good
  have nr : r.1 ≠ 0 ∧ r.2 ≠ 0 := ⟨fun h => good (.inl h),fun h => good (.inr h)⟩
  let q : Nonzero BLSScalar × Nonzero BLSScalar := (⟨r.1,nr.1⟩,⟨r.2,nr.2⟩)
  let d := PSDate.Privacy.date C.date C.pg p.ds p.cyclic (p.op w)
  let k := fun (m : Masks BLSScalar U N) (a : RangeReturn) =>
    (pure (p.finish (fun _ => none) b (rawAttemptAtTape p.stmt w (scalarAnswer b) (r,m)) a) :
      ProbComp (Output L N Msg × Table))
  rw [(EvalDistEq.bind_bind_swap ($ᵗ (Masks BLSScalar U N)) d k).prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ (fun a => ?_)
  let result := fun (m : Masks BLSScalar U N) =>
    p.finish (fun _ => none) b (rawAttemptAtTape p.stmt w (scalarAnswer b) (r,m)) a
  change Pr{let z ← (($ᵗ (Masks BLSScalar U N)) >>= fun m => pure (result m))}[z.1 = none] ≤ _
  rw [show (($ᵗ (Masks BLSScalar U N)) >>= fun m => pure (result m)) =
     result <$> ($ᵗ (Masks BLSScalar U N)) from by simp only [map_eq_bind_pure_comp, Function.comp_def],
     prEvent_map]
  exact (prEvent_congr _ _ _ (fun m => p.finish_reject w _ b a (r,m) nr)).trans_le
    (bbsResponse_zero_le p.stmt w x ok.related commit q nz)

end DeviceBinding.BbsDate.Config.Single
