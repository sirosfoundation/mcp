-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningReplay

namespace DeviceBinding.Signing

open OracleComp OracleSpec ENNReal

variable {F P Msg : Type} [Field F] [AddCommGroup P] [Module F P] [Fintype F]
variable (xModOrder : P → F) (G : P) (hash : Msg → F) (d : F)

/-- If every relevant digest has at least M usable nonces, charging all replay queries
costs at most n times two over M. This comparison fixes the original target before
running any replays. -/
theorem originalWin_le_allReplayWin (client : ReplayClient F P Msg) (n M : ℕ)
    (hBudget : ∀ st, IsQueryBoundP (client.replays (d • G) st) (fun q => q.isRight = true) n)
    (hNonces : ∀ message, M ≤ Fintype.card ↥(usableNonces xModOrder G d (hash message))) :
    Pr{let r ← (loggedReplayRun xModOrder G hash d client)}[OriginalWin xModOrder G (d • G) hash r] ≤
      Pr{let r ← (loggedReplayRun xModOrder G hash d client)}[AllReplayWin xModOrder G (d • G) hash r] +
        n * (2 / (M : ℝ≥0∞)) := by
  refine (prEvent_le_prEvent_add_prEvent_and_not _ _ _).trans (add_le_add le_rfl ?_)
  unfold loggedReplayRun
  refine prEvent_bind_le_of_forall_le _ _ _ fun original => ?_
  rcases original with ⟨⟨claim, st⟩, log⟩
  simp only [prEvent_norm]
  cases claim with
  | none =>
      exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => by
        obtain ⟨_, he, _⟩ := h.1
        cases he) zero_le
  | some claim =>
      by_cases hw : ClaimWin xModOrder G (d • G) hash log claim
      · have hv := replayFreshnessLoss xModOrder G hash d (client.replays (d • G) st)
          claim.message claim.signature hw.2.1.2.1 n log (hBudget st) hw.2.2
        refine (prEvent_mono_of_support _ _
          (fun z => ¬ Fresh z.2 claim.message claim.signature) fun z _ gap fresh => ?_).trans ?_
        · exact gap.2 ⟨claim, rfl, hw.1, hw.2.1, fresh⟩
        · refine hv.trans ?_
          gcongr
          exact_mod_cast hNonces claim.message
      · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => by
          obtain ⟨other, he, hvalid⟩ := h.1
          cases he
          exact hw hvalid) zero_le

omit [AddCommGroup P] [Module F P] [Fintype F] in
/-- The strong-forgery adversary uses the original candidate after forwarding every replay
signing call. A missing original output produces the invalid zero signature. -/
def replayForgeryReduction (client : ReplayClient F P Msg) (fallback : Msg) (Q : P) :
    OracleComp (SigningSpec F Msg) (Msg × Signature F) := do
  let (claim, st) ← client.original Q
  client.replays Q st
  pure ((claim.map (fun c => (c.message, c.signature))).getD (fallback, (0, 0)))

/-- The reduction forwards the very same signing calls. Its final oracle log is
the full log from the original execution and replays. -/
theorem replayForgeryReduction_run (client : ReplayClient F P Msg) (fallback : Msg) :
    (simulateQ (signingImpl xModOrder G hash d)
      (replayForgeryReduction client fallback (d • G))).run [] =
      (fun r => ((r.claim.map (fun c => (c.message, c.signature))).getD (fallback, (0, 0)), r.allLog)) <$>
        loggedReplayRun xModOrder G hash d client := by
  simp [loggedReplayRun, replayForgeryReduction, simulateQ_bind, StateT.run_bind, bind_pure_comp]

/-- Every full-log device win yields a strong signature forgery at the enrolled public
verification key. The reduction's freshness test uses the same full log. -/
theorem allReplayWin_le_reduction (client : ReplayClient F P Msg) (fallback : Msg) :
    Pr{let r ← (loggedReplayRun xModOrder G hash d client)}[AllReplayWin xModOrder G (d • G) hash r] ≤
      Pr{let z ← ((simulateQ (signingImpl xModOrder G hash d)
        (replayForgeryReduction client fallback (d • G))).run [])}[
        StrongWin xModOrder G (d • G) hash z.2 z.1.1 z.1.2] := by
  rw [replayForgeryReduction_run xModOrder G hash d client fallback]
  simp only [prEvent_norm]
  refine prEvent_mono _ _ _ fun r h => ?_
  obtain ⟨claim, hr, hwin⟩ := h
  simpa [hr] using hwin.2

/-- At fixed enrolled key, the original-run device game reduces to the full-log strong
forgery test plus the explicit replay collision loss.

The deterministic budget `n` counts all forwarded signing queries after the candidate
has been fixed. The socket extractor measures an unconditional expectation of complete
runs. Combining those quantities requires a cap on replay runs, a bound on signing calls
per run, and a tail bound for exceeding the replay cap. -/
theorem originalWin_le_reduction (client : ReplayClient F P Msg) (fallback : Msg) (n M : ℕ)
    (hBudget : ∀ st, IsQueryBoundP (client.replays (d • G) st) (fun q => q.isRight = true) n)
    (hNonces : ∀ message, M ≤ Fintype.card ↥(usableNonces xModOrder G d (hash message))) :
    Pr{let r ← (loggedReplayRun xModOrder G hash d client)}[OriginalWin xModOrder G (d • G) hash r] ≤
      Pr{let z ← ((simulateQ (signingImpl xModOrder G hash d)
        (replayForgeryReduction client fallback (d • G))).run [])}[
        StrongWin xModOrder G (d • G) hash z.2 z.1.1 z.1.2] + n * (2 / (M : ℝ≥0∞)) := by
  exact (originalWin_le_allReplayWin xModOrder G hash d client n M hBudget hNonces).trans
    (add_le_add (allReplayWin_le_reduction xModOrder G hash d client fallback) le_rfl)

end DeviceBinding.Signing
