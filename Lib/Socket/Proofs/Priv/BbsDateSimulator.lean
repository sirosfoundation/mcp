-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateJoint
import Socket.Proofs.Priv.TranscriptSimulator

/-! # The honest-verifier simulators for BBS and one date range -/

open OracleComp OracleSpec

namespace Socket

namespace DateRange

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {n : ℕ}
  [SampleableType F] [SampleableType G]

/-- Draw a challenge and public coordinates, and reconstruct the honest-verifier transcript. -/
def simulate (s : Statement F G n) : ProbComp (Option (First G n × F × Masks F n)) := do
  let c ← $ᵗ F
  (acceptedTranscript c ∘ observe s c) <$> ($ᵗ Transcript F G n)

variable [DecidableEq G]

/-- The witness-free simulator implements the date entry's exact HVZK contract. -/
theorem honestExecution_eq_simulate (s : Statement F G n) (w : Witness F n) (hw : Related s w) :
    entry.ids.honestExecution s w =ᵈ simulate s := by
  refine (entry.honestExecution_eq_simulator s w
    (fun c => observe s c <$> ($ᵗ Transcript F G n)) ?_).trans ?_
  · intro c
    refine EvalDistEq.trans ?_ (uniformTranscript_observe (transcriptEquiv s w c) (observe s c))
    simp only [EntryProver.attemptAt, entry, map_eq_bind_pure_comp, bind_assoc, pure_bind]
    refine EvalDistEq.bind_right ($ᵗ Tape F n : ProbComp (Tape F n)) fun t => ?_
    simp only [Function.comp_apply, observe_transcriptEquiv s w hw]
    exact EvalDistEq.rfl
  · simp only [simulate, ← comp_map]
    exact EvalDistEq.rfl

end DateRange

namespace BbsDate

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [SampleableType F] [SampleableType (Nonzero G)]

/-- Use the issuer exponent to simulate the core proof on its challenge-querying path. The
filter retains the honest law of aborts as well as successful transcripts. -/
noncomputable def simulate (s : Statement F G G₂ u) (x : F) :
    ProbComp (Option (First G × F × Scalars F u)) := do
  let c ← $ᵗ F
  (acceptedTranscript c ∘ observe s x c) <$> ($ᵗ Transcript F G u)

variable [SampleableType (Nonzero F)]

/-- With the issuer exponent, the BBS entry's HVZK contract has distance zero on its
challenge-querying path. -/
theorem honestExecution_eq_simulate (s : Statement F G G₂ u) (w : Witness F G u) (hw : Related s w)
    (x : F) (hx : x • s.bp₂ = s.pk) : entry.ids.honestExecution s w =ᵈ simulate s x := by
  refine (entry.honestExecution_eq_simulator s w
    (fun c => observe s x c <$> ($ᵗ Transcript F G u)) (fun c => attemptAt_eq_public s w hw x c hx)).trans ?_
  simp only [simulate, ← comp_map]
  exact EvalDistEq.rfl

variable [SampleableType G] [DecidableEq G]

/-- The joint simulator draws one shared nonidentity commitment and then runs both honest-verifier
simulators at that public point. The issuer exponent is the only secret input. -/
noncomputable def simulateJoint (s : Statement F G G₂ u) (x lo : F) (hY : s.Y₁ ≠ 0)
    (β : DateRange.Digits n F) (hβ : β (Fin.last n) ≠ 0) :
    ProbComp (Nonzero G × Option (First G × F × Scalars F u) ×
      Option (DateRange.First G n × F × DateRange.Masks F n)) := do
  let p ← $ᵗ Nonzero G
  let b ← simulate (s.withCommitment p) x
  let r ← DateRange.simulate (DateRange.statementForCommitment s.Y₀ s.Y₁ lo β hβ (s.cyclic ⟨s.Y₁, hY⟩) p)
  pure (p, b, r)

/-- The honest-issuer joint simulator has the exact group-level honest-verifier law, conditional
on the BBS attempt reaching its challenge and on accepted shared opening generation. -/
theorem honestJoint_eq_simulateJoint (s : Statement F G G₂ u) (w : Witness F G u) (hw : Issued s w)
    (x lo : F) (hx : x • s.bp₂ = s.pk) (hY : s.Y₁ ≠ 0)
    [SampleableType {o : F // w.msg s.index • s.Y₀ + o • s.Y₁ ≠ 0}]
    (β : DateRange.Digits n F) (hβ : β (Fin.last n) ≠ 0) (bits : DateRange.Digits n Bool)
    (hbits : DateRange.weighted β (DateRange.Witness.mk bits 0).bit = w.msg s.index - lo) :
    (do
      let o ← $ᵗ {o : F // w.msg s.index • s.Y₀ + o • s.Y₁ ≠ 0}
      let p : Nonzero G := ⟨w.msg s.index • s.Y₀ + o.val • s.Y₁, o.property⟩
      let b ← entry.ids.honestExecution (s.withCommitment p) (w.withOpening o.val)
      let r ← DateRange.entry.ids.honestExecution
        (DateRange.statementForCommitment s.Y₀ s.Y₁ lo β hβ (s.cyclic ⟨s.Y₁, hY⟩) p)
        ⟨bits, o.val⟩
      pure (p, b, r)) =ᵈ simulateJoint s x lo hY β hβ := by
  let e := commitmentOpeningEquiv s.Y₀ s.Y₁ (s.cyclic ⟨s.Y₁, hY⟩) (w.msg s.index)
  refine (uniformOpening_bind e (fun p o => do
    let b ← entry.ids.honestExecution (s.withCommitment p) (w.withOpening o.val)
    let r ← DateRange.entry.ids.honestExecution
      (DateRange.statementForCommitment s.Y₀ s.Y₁ lo β hβ (s.cyclic ⟨s.Y₁, hY⟩) p)
      ⟨bits, o.val⟩
    pure (p, b, r))).trans ?_
  refine EvalDistEq.bind_right ($ᵗ Nonzero G : ProbComp (Nonzero G)) fun p => ?_
  let o := e.symm p
  have hp : (⟨w.msg s.index • s.Y₀ + o.val • s.Y₁, o.property⟩ : Nonzero G) = p :=
    e.apply_symm_apply p
  have hb : Related (s.withCommitment p) (w.withOpening o.val) := by
    rw [← hp]
    exact related_withCommitment s w hw o.val o.property
  have hr : DateRange.Related
      (DateRange.statementForCommitment s.Y₀ s.Y₁ lo β hβ (s.cyclic ⟨s.Y₁, hY⟩) p)
      ⟨bits, o.val⟩ := by
    rw [← hp]
    exact DateRange.related_commitment s.Y₀ s.Y₁ lo β hβ (s.cyclic ⟨s.Y₁, hY⟩)
      (w.msg s.index) o.val o.property bits hbits
  exact EvalDistEq.bind (honestExecution_eq_simulate _ _ hb x hx) fun _ =>
    EvalDistEq.bind_left (DateRange.honestExecution_eq_simulate _ _ hr) _

end BbsDate

end Socket
