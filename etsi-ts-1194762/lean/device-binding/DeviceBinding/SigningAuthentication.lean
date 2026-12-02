-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningStarLiveCount

namespace DeviceBinding.Signing

open OracleComp OracleSpec ENNReal Rewinding Star

/-- Expectation of the actual complete-run count, without a chosen output type. -/
noncomputable def expectedCompleteRuns (count : ProbComp ℕ) : ℝ≥0∞ :=
  expRuns ((fun n => ((), n)) <$> count)

theorem expectedCompleteRuns_tail (count : ProbComp ℕ) (T : ℕ) (hT : 0 < T) :
    Pr{let n ← count}[T < n] ≤ expectedCompleteRuns count / (T : ℝ≥0∞) := by
  simpa only [expectedCompleteRuns, prEvent_norm] using
    runCount_tail ((fun n => ((), n)) <$> count) T hT

theorem expectedCompleteRuns_map {A : Type} (run : ProbComp (A × ℕ)) :
    expectedCompleteRuns (Prod.snd <$> run) = expRuns run := by
  simp only [expectedCompleteRuns, Functor.map_map, expRuns_eq_expectedCalls]
  exact expectedCalls_map_output (fun _ : A => ()) run

section FiniteMachine

variable {F P Msg : Type} [Field F] [AddCommGroup P] [Module F P] [Fintype F]
variable (xModOrder : P → F) (G : P) (hash : Msg → F) (d : F)

/-- Use the unconditional expectation of the same live machine that supplies
the capped adversary. Its shared-prefix coupling needs no separate count law. -/
theorem lateOriginalWin_expected_le (hG : G ≠ 0) (client : LateReplayClient F P Msg) (fallback : Msg)
    (finished : client.State → Option (Option (Signature F)))
    (next : P → client.State → OracleComp (SigningSpec F Msg)
      (Option (client.State ⊕ Signature F)))
    (T B per M : ℕ) (runBound : ℝ≥0∞) (hT : 0 < T)
    (hPer : ∀ st, IsQueryBoundP (next (d • G) st) (fun query => query.isRight = true) per)
    (hNonces : ∀ message, M ≤ Fintype.card ↥(usableNonces xModOrder G d (hash message)))
    (hMean : expectedCompleteRuns (liveReplayCount xModOrder G hash d client finished next (B + T))
      ≤ runBound) :
    Pr{let r ← (lateReplayRun xModOrder G hash d (cutoffLateClient client finished next (B + T)))}[
      LateOriginalWin xModOrder G (d • G) hash r] ≤
      Pr{let z ← ((simulateQ (signingImpl xModOrder G hash d)
        (lateForgeryReduction (cutoffLateClient client finished next T) fallback (d • G))).run [])}[
        StrongWin xModOrder G (d • G) hash z.2 z.1.1 z.1.2] +
        (T * per : ℕ) * (2 / (M : ℝ≥0∞)) + runBound / (T : ℝ≥0∞) := by
  let hc := liveReplayCutoffCoupling xModOrder G hash d client finished next T B
  have hbudget := cutoffLateClient_budget client finished next (d • G) T per hPer
  have hcrypto := lateOriginalWin_le_reduction xModOrder G hash d hG
    (cutoffLateClient client finished next T) fallback (T * per) M hbudget hNonces
  have htail := (expectedCompleteRuns_tail
    (liveReplayCount xModOrder G hash d client finished next (B + T)) T hT).trans
    (ENNReal.div_le_div_right hMean _)
  exact (cutoffWin_le hc (LateOriginalWin xModOrder G (d • G) hash)).trans (add_le_add hcrypto htail)

end FiniteMachine

section Assembly

variable {Original Outcome Auxiliary : Type}

/-- Isolate the extraction loss and local break event at the joint experiment,
then use the full-outcome marginal to score the remaining successes. -/
theorem originalPositionWin_le_of_joint
    (original : ProbComp Original) (coveredWin : Original → Prop)
    (full : ProbComp Outcome) (win : Outcome → Prop)
    (attempt : ProbComp (Outcome × Auxiliary)) (extractSuccess bad : Outcome × Auxiliary → Prop)
    (loss : ℝ≥0∞) (hFullLaw : Prod.fst <$> attempt =ᵈ full)
    (hExtract : Pr{let z ← original}[coveredWin z] - loss ≤ Pr{let z ← attempt}[extractSuccess z])
    (hLocal : ∀ z ∈ support attempt, extractSuccess z → win z.1 ∨ bad z) :
    Pr{let z ← original}[coveredWin z] ≤
      loss + Pr{let z ← attempt}[bad z] + Pr{let z ← full}[win z] := by
  have hj := (prEvent_mono_of_support attempt extractSuccess (fun z => win z.1 ∨ bad z) hLocal).trans
    (prEvent_or_le attempt (fun z => win z.1) bad)
  have he : Pr{let z ← attempt}[win z.1] = Pr{let z ← full}[win z] := by
    simpa only [prEvent_norm] using hFullLaw.prEvent_eq win
  rw [he] at hj
  simpa only [add_assoc, add_comm, add_left_comm] using tsub_le_iff_right.mp (hExtract.trans hj)

end Assembly

section FirstAccepting

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : Fin m → Socket.PairSlot Chal)
variable {F P Msg Memo : Type} [Field F] [AddCommGroup P] [Module F P] [Fintype F]
variable {Original Auxiliary : Type}

/-- Covered original positional success is bounded by the extraction loss,
local break event, named capped strong-forgery adversary, replay collision
loss and complete-run cutoff tail. The expectation is unconditional over
the full live machine, including rejected original runs and failed replays. -/
theorem firstAcceptingAuthentication_le (xModOrder : P → F) (G : P) (hash : Msg → F) (secret : F)
    (hG : G ≠ 0) (fallback : Msg) (multiplicity q T B per M : ℕ) (hT : 0 < T)
    (init : P → OracleComp (SigningSpec F Msg) Memo)
    (pass : P → (Fin (q + m) → Chal) → Memo →
      OracleComp (SigningSpec F Msg) (RunOut m q Out × Memo))
    (target : (Fin (q + m) → Chal) → RunOut m q Out → Option (LateTarget P Msg))
    (recover : Option (Out × ((i : Fin m) → Proof i)) → Option (Signature F))
    (hPer : ∀ key memo, IsQueryBoundP (pass (secret • G) key memo)
      (fun query => query.isRight = true) per)
    (hNonces : ∀ message, M ≤ Fintype.card ↥(usableNonces xModOrder G secret (hash message)))
    (hHorizon : m * (Fintype.card Chal - 1) ≤ B + T)
    (hMean : expectedCompleteRuns (directFirstAcceptingSignedCount xModOrder G hash secret
      S κ q init pass) ≤ 1 + (multiplicity * (q + m) : ℝ≥0∞))
    (original : ProbComp Original) (coveredWin : Original → Prop)
    (attempt : ProbComp (LateOutcome F P Msg × Auxiliary))
    (extractSuccess bad : LateOutcome F P Msg × Auxiliary → Prop) (loss : ℝ≥0∞)
    (hFullLaw : Prod.fst <$> attempt =ᵈ lateReplayRun xModOrder G hash secret
      (firstAcceptingSigningClient S κ q (B + T) init pass target recover))
    (hExtract : Pr{let z ← original}[coveredWin z] - loss ≤ Pr{let z ← attempt}[extractSuccess z])
    (hLocal : ∀ z ∈ support attempt, extractSuccess z →
      LateOriginalWin xModOrder G (secret • G) hash z.1 ∨ bad z) :
    Pr{let z ← original}[coveredWin z] ≤
      loss + Pr{let z ← attempt}[bad z] +
      Pr{let z ← ((simulateQ (signingImpl xModOrder G hash secret)
        (lateForgeryReduction (firstAcceptingSigningClient S κ q T init pass target recover)
          fallback (secret • G))).run [])}[
        StrongWin xModOrder G (secret • G) hash z.2 z.1.1 z.1.2] +
      (T * per : ℕ) * (2 / (M : ℝ≥0∞)) +
      (1 + (multiplicity * (q + m) : ℝ≥0∞)) / (T : ℝ≥0∞) := by
  let full := firstAcceptingSigningClient S κ q (B + T) init pass target recover
  have hCount := firstAcceptingSigningClient_count_eq xModOrder G hash secret S κ q (B + T)
    init pass target recover hHorizon
  have hLiveMean : expectedCompleteRuns (liveReplayCount xModOrder G hash secret full
      (signingCursorFinished recover) (signingCursorNext pass recover) (B + T)) ≤
        1 + (multiplicity * (q + m) : ℝ≥0∞) := by
    exact hCount ▸ hMean
  have hcap : cutoffLateClient full (signingCursorFinished recover) (signingCursorNext pass recover) T =
      firstAcceptingSigningClient S κ q T init pass target recover := rfl
  have hcrypto := lateOriginalWin_expected_le xModOrder G hash secret hG full fallback
    (signingCursorFinished recover) (signingCursorNext pass recover) T B per M
    (1 + (multiplicity * (q + m) : ℝ≥0∞)) hT
    (signingCursorNext_budget pass recover (secret • G) per hPer) hNonces hLiveMean
  have hbound := originalPositionWin_le_of_joint original coveredWin
    (lateReplayRun xModOrder G hash secret full)
    (LateOriginalWin xModOrder G (secret • G) hash)
    attempt extractSuccess bad loss hFullLaw hExtract hLocal
  simpa only [← add_assoc, hcap] using hbound.trans (add_le_add le_rfl hcrypto)

end FirstAccepting
end DeviceBinding.Signing
