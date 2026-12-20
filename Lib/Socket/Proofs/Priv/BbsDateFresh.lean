-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateAverage

/-! # Averaged completeness from a fresh random oracle -/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal Stmt Wit Commit State Resp Proof : Type} [DecidableEq H] [SampleableType Chal]
  {relB : Stmt → Wit → Bool}

/-- Extra attempts only occur after rejection. Hence overall failure is no more likely than
failure of the first attempt, even if later challenges use the cache. -/
theorem fsRunPrepared_abort_le_first (ep : EntryProver Stmt Wit Commit State Chal Resp Proof relB)
    (prepare : Stmt → Wit → ProbComp (Option (Commit × State)))
    (hashIn : Stmt → Commit → H) (s : Stmt) (w : Wit) (n : ℕ) (σ : Cache H Chal) :
    Pr{let z ← (simulateQ roImpl (ep.fsRunPrepared prepare hashIn s w (n + 1))).run σ}[z.1 = none] ≤
      Pr{let z ← (simulateQ roImpl (ep.fsRunPrepared prepare hashIn s w 1)).run σ}[z.1 = none] := by
  rw [run_fsRunPrepared_succ, run_fsRunPrepared_succ]
  refine prEvent_bind_mono_of_forall_le (prepare s w) _ _
    (fun z : Option Proof × Cache H Chal => z.1 = none) (fun z : Option Proof × Cache H Chal => z.1 = none) fun prep => ?_
  cases prep with
  | none => simp [EntryProver.fsRunPrepared]
  | some x =>
    refine prEvent_bind_mono_of_forall_le ((roStep (hashIn s x.1)).run σ) _ _ _ _ fun y => ?_
    refine prEvent_bind_mono_of_forall_le (ep.ids.respond s w x.2 y.1) _ _ _ _ fun oz => ?_
    cases oz with
    | none => simp [EntryProver.fsRunPrepared]
    | some z => exact le_rfl

namespace BbsDate

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u : ℕ} [SampleableType F] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)]
  {H : Type} [DecidableEq H]

omit [SampleableType (Nonzero G)] in
private theorem raw_first_abort_eq (s : Statement F G G₂ u) (w : Witness F G u)
    (hashIn : Statement F G G₂ u → First G → H) :
    Pr{let z ← (simulateQ roImpl (entry.fsRunPrepared rawPrepare hashIn s w 1)).run (fun _ => none)}[
      z.1 = none] = Pr{let z ← rawHonestExecution s w}[z = none] := by
  rw [run_fsRunPrepared_succ, rawHonestExecution, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun r => congrArg (fun p => Pr{let a ← rawPrepare s w}[a = r] * p) ?_
  cases r with
  | none => simp [EntryProver.fsRunPrepared]
  | some a =>
    obtain ⟨a, st⟩ := a
    dsimp only
    rw [roStep_run_fresh (hashIn s a) (fun _ => none) rfl, bind_map_left,
      prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    refine tsum_congr fun c => congrArg (fun p => Pr{let x ← $ᵗ F}[x = c] * p) ?_
    rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    refine tsum_congr fun oz => congrArg (fun p => Pr{let x ← entry.ids.respond s w st c}[x = oz] * p) ?_
    cases oz <;> simp [EntryProver.fsRunPrepared, acceptedTranscript]

/-- Against an initially empty random oracle, the raw four-attempt BBS prover's averaged abort
rate is bounded by the first fresh attempt. No independence across retry challenges is used. -/
theorem rawProve_fresh_abort_le (s : Statement F G G₂ u) (w : Witness F G u) (hw : Related s w)
    (hashIn : Statement F G G₂ u → First G → H) :
    Pr{let z ← (simulateQ roImpl (rawProve hashIn s w)).run (fun _ => none)}[z.1 = none] ≤
      ((u + 8 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ := by
  refine (fsRunPrepared_abort_le_first entry rawPrepare hashIn s w 3 (fun _ => none)).trans ?_
  rw [raw_first_abort_eq s w hashIn]
  exact rawHonestExecution_abort_le s w hw

end BbsDate
end Socket
