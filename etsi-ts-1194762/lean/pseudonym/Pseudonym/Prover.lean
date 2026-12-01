-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Pseudonym.Protocol
import Socket.Proofs.S1
import Socket.Proofs.Priv.Perfect
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
The one-round honest prover on admitted public statements. Its uniform vector models
the ideal independent masks; the profile sampler's statistical distance is separate.
The simulator receives the statement, including the public pseudonym, and no openings.
-/

open OracleComp ENNReal
open Socket Star

namespace Pseudonym

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}

noncomputable def validB (pg : PedGens G) (s : Statement G k) (w : Openings F k) : Bool := by
  classical exact decide (ValidWitness pg s w)

@[simp] theorem validB_iff (pg : PedGens G) (s : Statement G k) (w : Openings F k) :
    validB pg s w = true ↔ ValidWitness pg s w := by classical simp [validB]

variable [SampleableType (Openings F k)]

noncomputable def entry (pg : PedGens G) :
    EntryProver (Statement G k) (Openings F k) (First G k) (Openings F k)
      F (Openings F k) (Proof F k) (validB pg) where
  ids := {
    commit := fun s _ => do
      let a ← $ᵗ (Openings F k)
      pure (representation pg s a, a)
    respond := fun _ w a c => pure (some (responseShift c w a))
    verify := fun s t c z => by classical exact decide (s.valid ∧ representation pg s z = t + c • s.target) }
  tries := 1
  toProof := fun _ c z => (c, z)

variable {H : Type} [DecidableEq H] [SampleableType F] [DecidableEq F]

omit [DecidableEq H] [SampleableType F] [DecidableEq F] in
theorem entry_run (pg : PedGens G) (hashIn : Statement G k → First G k → H)
    (s : Statement G k) (w : Openings F k) (f : H → F) :
    simulateQ (fnImpl f) ((entry pg).prove hashIn s w) =
    (fun a : Openings F k => let c := f (hashIn s (representation pg s a)); some (c, responseShift c w a))
      <$> ($ᵗ (Openings F k)) := by
  simp only [EntryProver.prove, entry, EntryProver.fsRun, liftComp_bind, liftComp_pure,
    simulateQ_bind, simulateQ_pure, fnImpl_liftComp, bind_assoc, pure_bind, map_eq_bind_pure_comp]
  refine bind_congr fun a => ?_
  simp [fnImpl]

omit [DecidableEq H] [SampleableType F] in
theorem entry_complete (pg : PedGens G) (hashIn : Statement G k → First G k → H) :
    ProverComplete (fs (F := F) pg) hashIn (ValidWitness pg) ((entry pg).prove hashIn) 0 := by
  intro s w hw f
  rw [entry_run]
  refine ⟨by simp, fun π hπ => ?_⟩
  simp only [support_map, Set.mem_image, Option.some.injEq] at hπ
  obtain ⟨a, _, rfl⟩ := hπ
  unfold CompactFS.accepts
  rw [recompute_honest pg s w a hw]
  classical simp [fs, hw.1]

section simulation

variable (pg : PedGens G)

noncomputable def simulateFixed (s : Statement G k) (c : F) :
    ProbComp (First G k × Option (Openings F k)) := do
  let z ← $ᵗ (Openings F k)
  pure ((fs pg).firstMsg s (c,z), some z)

omit [SampleableType F] [DecidableEq F] in
theorem attempt_simulated (s : Statement G k) (w : Openings F k)
    (hw : ValidWitness pg s w) (c : F) :
    (entry pg).attemptAt s w c =ᵈ simulateFixed pg s c := by
  let K := fun z : Openings F k =>
    (pure ((fs pg).firstMsg s (c,z), some z) : ProbComp _)
  have heq : (entry pg).attemptAt s w c =
      ((fun a => responseShift c w a) <$> ($ᵗ (Openings F k))) >>= K := by
    simp only [EntryProver.attemptAt, entry, bind_assoc, pure_bind, bind_map_left, K]
    exact bind_congr fun a => by rw [recompute_honest pg s w a hw]
  rw [heq]
  exact EvalDistEq.bind_left (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (responseShift c w).bijective) K

omit [SampleableType F] [DecidableEq F] in
theorem entry_wi : WIPerChallenge (entry (F := F) (k := k) pg) := by
  intro s w w' hw hw' c
  exact (attempt_simulated pg s w (validB_iff .. |>.mp hw) c).trans
    (attempt_simulated pg s w' (validB_iff .. |>.mp hw') c).symm

omit [DecidableEq F] in
theorem entry_private (hashIn : Statement G k → First G k → H) :
    PrivPerfect (fun s w => validB (F := F) pg s w = true) ((entry pg).prove hashIn) :=
  Socket.privPerfect _ _ (entry_wi pg)

noncomputable def simulateTranscript (s : Statement G k) :
    ProbComp (Option (First G k × F × Openings F k)) := do
  let c ← $ᵗ F
  let z ← $ᵗ (Openings F k)
  pure (some ((fs pg).firstMsg s (c, z), c, z))

omit [DecidableEq F] in
theorem honest_simulated (s : Statement G k) (w : Openings F k) (hw : ValidWitness pg s w) :
    (entry pg).ids.honestExecution s w =ᵈ simulateTranscript pg s := by
  let K := fun (c : F) (z : Openings F k) => (pure (some ((fs pg).firstMsg s (c,z), c, z)) : ProbComp _)
  have he : (entry pg).ids.honestExecution s w = (do
      let a ← $ᵗ (Openings F k)
      let c ← $ᵗ F
      K c (responseShift c w a)) := by
    simp only [IdenSchemeWithAbort.honestExecution, entry, bind_assoc, pure_bind, K]
    exact bind_congr fun a => bind_congr fun c => by rw [recompute_honest pg s w a hw]; rfl
  rw [he]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun c => ?_)
  have h := EvalDistEq.bind_left (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (responseShift c w).bijective) (K c)
  simpa only [bind_map_left] using h

end simulation
end Pseudonym
