-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateSimulator
import Socket.Proofs.Priv.BeforeChallenge
import Socket.Proofs.Priv.UniformFilter

/-! # The raw zero-randomizer check before the BBS challenge query -/

open OracleComp OracleSpec

namespace Socket.BbsDate

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u : ℕ} [SampleableType F] [SampleableType (Nonzero F)]

/-- ProofInit checks both randomizers for zero before the challenge query. -/
def Ready (r : F × F) : Prop := r.1 ≠ 0 ∧ r.2 ≠ 0

def readyEquiv : {r : F × F // Ready r} ≃ Randomizers F where
  toFun r := (⟨r.val.1, r.property.1⟩, ⟨r.val.2, r.property.2⟩)
  invFun r := ⟨(r.1.val, r.2.val), r.1.property, r.2.property⟩
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

open Classical in
/-- The probability and timing of the initial check come from the original full-field draws. -/
noncomputable def preCheck : ProbComp Bool :=
  (fun r : F × F => decide (Ready r)) <$> ($ᵗ (F × F))

open Classical in
/-- Each attempt uses two unfiltered scalar draws and stops before the oracle when either is
zero. The remaining masks are fresh and used only on the challenge-querying path. -/
noncomputable def rawPrepare (s : Statement F G G₂ u) (w : Witness F G u) :
    ProbComp (Option (First G × Tape F u)) := do
  let r ← $ᵗ (F × F)
  if hr : Ready r then
    let m ← $ᵗ Scalars F u
    let t : Tape F u := (readyEquiv ⟨r, hr⟩, m)
    pure (some (first s w t, t))
  else
    pure none

/-- The real preparation is equivalent to the original rejection bit followed on success by
independent uniform nonzero randomizers. There is still a pre-challenge failure branch. -/
theorem rawPrepare_eq_gate (s : Statement F G G₂ u) (w : Witness F G u) :
    rawPrepare s w =ᵈ entry.gatedCommit (preCheck (F := F)) s w := by
  classical
  let : SampleableType {r : F × F // Ready r} := SampleableType.ofEquiv readyEquiv.symm
  let finish : Randomizers F → ProbComp (Option (First G × Tape F u)) := fun a => do
    let m ← $ᵗ Scalars F u
    pure (some (first s w (a, m), (a, m)))
  have split := uniformFilter_bind (Ready (F := F)) (finish ∘ readyEquiv) (pure none)
  refine split.trans ?_
  simp only [EntryProver.gatedCommit, preCheck, bind_map_left, decide_eq_true_eq]
  refine EvalDistEq.bind_right ($ᵗ (F × F) : ProbComp (F × F)) fun r => ?_
  by_cases hr : Ready r
  · simp only [hr, ite_true]
    have h := SampleableType.map_uniformSample_evalDistEq_of_bijective (readyEquiv (F := F)).bijective
    have hr := EvalDistEq.bind_left h finish
    have step : (($ᵗ {r : F × F // Ready r}) >>= (finish ∘ readyEquiv)) =ᵈ
        (($ᵗ Randomizers F) >>= finish) := by
      simpa only [bind_map_left, Function.comp_def] using hr
    refine step.trans ?_
    simp only [finish, entry, map_eq_bind_pure_comp, SampleableType.uniformSample_prod_eq_bind,
      bind_assoc, pure_bind]
    exact EvalDistEq.rfl
  · simp only [hr, ite_false]
    exact EvalDistEq.rfl

/-- The group-level four-attempt BBS prover uses the real pre-challenge rejection. -/
noncomputable def rawProve {H : Type}
    (hashIn : Statement F G G₂ u → First G → H) :
    Prover H F (Statement F G G₂ u) (Witness F G u) (Proof F G u) :=
  fun s w => entry.fsRunPrepared rawPrepare hashIn s w (entry (F := F) (G := G) (G₂ := G₂) (u := u)).tries

variable [SampleableType (Nonzero G)]

/-- The raw four-attempt BBS part has exact proof and cache privacy, including early rejection
and rejection after a challenge query. -/
theorem privPerfect_rawProve {H : Type} [DecidableEq H]
    (hashIn : Statement F G G₂ u → First G → H) : PrivPerfect Related (rawProve hashIn) := by
  intro s w w' hw hw' σ
  refine (fsRunPrepared_congr entry hashIn s w (rawPrepare_eq_gate s w) _ σ).trans ?_
  refine EvalDistEq.trans ?_ (fsRunPrepared_congr entry hashIn s w' (rawPrepare_eq_gate s w') _ σ).symm
  exact privPerfect_beforeChallenge entry preCheck hashIn wiPerChallenge_entry s w w'
    ((relatedCheck_iff s w).mpr hw) ((relatedCheck_iff s w').mpr hw') σ

/-- The raw honest-verifier attempt retains the pre-challenge failure and response abort. -/
noncomputable def rawHonestExecution (s : Statement F G G₂ u) (w : Witness F G u) :
    ProbComp (Option (First G × F × Scalars F u)) := do
  match ← rawPrepare s w with
  | none => pure none
  | some (a, st) =>
    let c ← $ᵗ F
    let oz ← entry.ids.respond s w st c
    pure (acceptedTranscript c (a, oz))

/-- The issuer simulator uses the same witness-independent pre-challenge failure law. -/
noncomputable def simulateRaw (s : Statement F G G₂ u) (x : F) :
    ProbComp (Option (First G × F × Scalars F u)) := do
  if ← preCheck (F := F) then simulate s x else pure none

/-- The full raw honest-verifier attempt, including pre-challenge failure, has an exact
honest-issuer simulator. -/
theorem rawHonestExecution_eq_simulateRaw (s : Statement F G G₂ u) (w : Witness F G u)
    (hw : Related s w) (x : F) (hx : x • s.bp₂ = s.pk) :
    rawHonestExecution s w =ᵈ simulateRaw s x := by
  unfold rawHonestExecution
  refine (EvalDistEq.bind_left (rawPrepare_eq_gate s w) _).trans ?_
  simp only [simulateRaw, EntryProver.gatedCommit, bind_assoc]
  refine EvalDistEq.bind_right (preCheck (F := F)) fun ready => ?_
  cases ready
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    exact EvalDistEq.rfl
  · simp only [ite_true, bind_map_left]
    exact honestExecution_eq_simulate s w hw x hx

end Socket.BbsDate
