-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateJoint
import Socket.Proofs.S1

/-! # Group-level completeness and the zero-challenge obstruction -/

open OracleComp OracleSpec ENNReal

namespace Socket

namespace DateRange

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {n : ℕ}

variable [DecidableEq G]

/-- Compact verification of the group-level date proof. -/
def compactFS : Star.CompactFS (Statement F G n) (Proof F G n) (First G n) F where
  checks s π := decide (weighted s.bases π.2.1 = s.Cprime)
  firstMsg s π := recoverFirst s π.1 π.2.1 π.2.2
  chal _ π := π.1

variable [SampleableType F] {H : Type}

private theorem prove_run (s : Statement F G n) (w : Witness F n)
    (hashIn : Statement F G n → First G n → H) (f : H → F) :
    simulateQ (fnImpl f) (entry.prove hashIn s w) =
      (fun t => some (f (hashIn s (first s w t)), digitCommitments s w t.1,
        respond s w t (f (hashIn s (first s w t))))) <$> ($ᵗ Tape F n) := by
  simp only [EntryProver.prove, entry, EntryProver.fsRun, simulateQ_bind, simulateQ_pure,
    fnImpl_liftComp, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  refine bind_congr fun t => ?_
  simp only [Function.comp_apply, pure_bind]
  rw [simulateQ_spec_query]
  rfl

variable [DecidableEq F]

/-- On well-framed valid input the date prover never aborts for any challenge function, and
its proof passes compact verification with the challenge it queried. -/
theorem proverComplete_entry (hashIn : Statement F G n → First G n → H) :
    ProverComplete compactFS hashIn Related (entry.prove hashIn) 0 := by
  intro s w hw f
  rw [prove_run]
  refine ⟨by simp, fun π hπ => ?_⟩
  simp only [support_map, Set.mem_image, Option.some.injEq] at hπ
  obtain ⟨t, _, rfl⟩ := hπ
  simp [Star.CompactFS.accepts, compactFS, weighted_digitCommitments s w hw, recoverFirst_respond]

end DateRange

namespace BbsDate

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u : ℕ}

private theorem finalize_zero (s : Statement F G G₂ u) (a : First G) (z : Scalars F u) :
    finalize s a 0 z = none := by
  simp [finalize, Accepts]

variable [SampleableType F] [SampleableType (Nonzero F)] {H : Type}

/-- Every BBS attempt whose challenge is zero rejects, irrespective of how many attempts remain. -/
theorem fsRun_zeroChallenge (s : Statement F G G₂ u) (w : Witness F G u)
    (hashIn : Statement F G G₂ u → First G → H) (n : ℕ) :
    simulateQ (fnImpl fun _ : H => (0 : F)) (entry.fsRun hashIn s w n) =ᵈ
      (pure none : ProbComp (Option (Proof F G u))) := by
  induction n with
  | zero => simp [EntryProver.fsRun]
  | succ n ih =>
    simp only [EntryProver.fsRun, simulateQ_bind, fnImpl_liftComp]
    refine (EvalDistEq.bind_right (entry.ids.commit s w) fun t => ?_).trans (EvalDistEq.bind_const _ _)
    rw [simulateQ_spec_query]
    simp only [fnImpl, pure_bind, entry, finalize_zero]
    simpa only [simulateQ_pure, pure_bind, entry] using ih

variable [DecidableEq F]

/-- The BBS entry's abort bound in the fixed-function socket contract must be at least one.
A constant-zero challenge function is enough to witness this obstruction. -/
theorem proverComplete_requires_one (fs : Star.CompactFS (Statement F G G₂ u) (Proof F G u) (First G) F)
    (hashIn : Statement F G G₂ u → First G → H) (s : Statement F G G₂ u) (w : Witness F G u)
    (hw : Related s w) (δ : ℝ≥0∞) (h : ProverComplete fs hashIn Related (entry.prove hashIn) δ) :
    1 ≤ δ := by
  have hb := (h s w hw (fun _ => 0)).1
  unfold EntryProver.prove at hb
  rw [(fsRun_zeroChallenge s w hashIn entry.tries).prEvent_eq (· = none)] at hb
  simpa using hb

end BbsDate

end Socket
