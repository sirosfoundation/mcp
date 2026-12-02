-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningReduction
import Socket.FirstAccepting
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Charging a replay cutoff to the real extractor's run count

The cutoff gives a deterministic number of replay callbacks. A per-callback bound on
forwarded signing queries then supplies the budget of the randomized-signing reduction.
The tail term uses the run count actually returned by the first-accepting extractor.

The integration hypothesis is a joint execution of the full signing client, the capped
signing client, and the extractor count. The two clients must produce the same outcome
when that count fits the cap. This is the behavioral link to the device extractor.
-/

namespace DeviceBinding.Signing

open OracleComp OracleSpec ENNReal MeasureTheory Rewinding Star

/-- Each continuation is one additional replay and carries the next replay's state. -/
def cappedReplays {F Msg State : Type}
    (next : State → OracleComp (SigningSpec F Msg) (Option State)) :
    ℕ → State → OracleComp (SigningSpec F Msg) Unit
  | 0, _ => pure ()
  | n + 1, st => do
      match ← next st with
      | none => pure ()
      | some st' => cappedReplays next n st'

/-- The deterministic cap multiplies the maximum number of signing calls per replay. -/
theorem cappedReplays_budget {F Msg State : Type}
    (next : State → OracleComp (SigningSpec F Msg) (Option State)) (per : ℕ)
    (hstep : ∀ st, IsQueryBoundP (next st) (fun q => q.isRight = true) per) :
    ∀ (T : ℕ) (st : State),
      IsQueryBoundP (cappedReplays next T st) (fun q => q.isRight = true) (T * per) := by
  intro T
  induction T with
  | zero =>
      intro st
      exact isQueryBoundP_pure _ _ _
  | succ T ih =>
      intro st
      rw [cappedReplays, Nat.succ_mul, Nat.add_comm (T * per) per]
      refine isQueryBoundP_bind (hstep st) (fun reply _ => ?_)
      cases reply with
      | none => exact isQueryBoundP_pure _ _ _
      | some nextState => exact ih nextState

/-- Use the same original execution and cap the number of additional replay callbacks. -/
def cutoffClient {F P Msg : Type} (client : ReplayClient F P Msg)
    (next : P → client.State → OracleComp (SigningSpec F Msg) (Option client.State))
    (T : ℕ) : ReplayClient F P Msg where
  State := client.State
  original := client.original
  replays Q := cappedReplays (next Q) T

/-- The behavioral link supplies one coupling, with marginals for the two games and the
real complete-run count, and outcome equality whenever the count fits the cap. -/
structure ReplayCutoffCoupling {A : Type} (full capped : ProbComp A)
    (count : ProbComp ℕ) (T : ℕ) where
  joint : ProbComp (A × A × ℕ)
  fullLaw : Prod.fst <$> joint =ᵈ full
  cappedLaw : (fun r => r.2.1) <$> joint =ᵈ capped
  countLaw : (fun r => r.2.2) <$> joint =ᵈ count
  underCap : ∀ r ∈ support joint, r.2.2 ≤ T → r.1 = r.2.1

/-- The coupled cutoff loses only executions whose actual count exceeds the cap. -/
theorem cutoffWin_le {A : Type} {full capped : ProbComp A} {count : ProbComp ℕ} {T : ℕ}
    (coupled : ReplayCutoffCoupling full capped count T) (win : A → Prop) :
    Pr{let r ← full}[win r] ≤ Pr{let r ← capped}[win r] + Pr{let n ← count}[T < n] := by
  rw [← coupled.fullLaw.prEvent_eq win, ← coupled.cappedLaw.prEvent_eq win,
    ← coupled.countLaw.prEvent_eq (fun n => T < n)]
  simp only [prEvent_norm]
  refine (prEvent_mono_of_support _ _
    (fun r : A × A × ℕ => win r.2.1 ∨ T < r.2.2) (fun r hr hw => ?_)).trans
    (prEvent_or_le _ _ _)
  by_cases hn : r.2.2 ≤ T
  · exact Or.inl (coupled.underCap r hr hn ▸ hw)
  · exact Or.inr (Nat.lt_of_not_ge hn)

/-- Markov's inequality for the complete-run count returned by a Star computation. -/
theorem runCount_tail {A : Type} (run : ProbComp (A × ℕ)) (T : ℕ) (hT : 0 < T) :
    Pr{let z ← run}[T < z.2] ≤ expRuns run / (T : ℝ≥0∞) := by
  let count := Prod.snd <$> run
  have hn : (T : ℝ≥0∞) ≠ 0 := by exact_mod_cast hT.ne'
  have hf : AEMeasurable (fun n : ℕ => (n : ℝ≥0∞)) (evalDist count) :=
    Measurable.of_discrete.aemeasurable
  have hm := meas_ge_le_lintegral_div (ε := (T : ℝ≥0∞)) hf hn (by simp)
  have he : {n : ℕ | (T : ℝ≥0∞) ≤ (n : ℝ≥0∞)} = {n | T ≤ n} := by
    ext n
    simp
  rw [he, ← prEvent_eq_evalDist_of_discrete, ← expectedCalls_eq_lintegral_counter,
    ← expRuns_eq_expectedCalls] at hm
  refine le_trans ?_ hm
  simp only [count, prEvent_norm]
  exact prEvent_mono _ _ _ fun _ h => Nat.le_of_lt h

section FirstAccepting

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : Fin m → Socket.PairSlot Chal)

/-- The cutoff tail of the frozen first-accepting extractor's actual run count. -/
theorem firstAccepting_runCap_tail (multiplicity q T : ℕ) (hd : HashMult S multiplicity)
    (prover : OracleComp (ProverSpec H Chal) Out) (hT : 0 < T) :
    Pr{let z ← (Socket.FirstAccepting.extract S κ q prover)}[T < z.2] ≤
      (1 + (multiplicity * (q + m) : ℝ≥0∞)) / (T : ℝ≥0∞) :=
  (runCount_tail (Socket.FirstAccepting.extract S κ q prover) T hT).trans
    (ENNReal.div_le_div_right (Socket.FirstAccepting.extract_cost S κ multiplicity hd q prover) _)

variable {F P Msg : Type} [Field F] [AddCommGroup P] [Module F P] [Fintype F]

/-- Combine the randomized-signing loss with the real extractor's cutoff tail.
The first-accepting count includes the base run. Charging up to T additional
callbacks is a conservative signing-query budget. -/
theorem originalWin_cutoff_le (xModOrder : P → F) (G : P) (hash : Msg → F) (secret : F)
    (client : ReplayClient F P Msg) (fallback : Msg)
    (next : P → client.State → OracleComp (SigningSpec F Msg) (Option client.State))
    (multiplicity q T per M : ℕ) (hd : HashMult S multiplicity)
    (prover : OracleComp (ProverSpec H Chal) Out) (hT : 0 < T)
    (hPer : ∀ st, IsQueryBoundP (next (secret • G) st) (fun query => query.isRight = true) per)
    (hNonces : ∀ message, M ≤ Fintype.card ↥(usableNonces xModOrder G secret (hash message)))
    (coupled : ReplayCutoffCoupling
      (loggedReplayRun xModOrder G hash secret client)
      (loggedReplayRun xModOrder G hash secret (cutoffClient client next T))
      (Prod.snd <$> Socket.FirstAccepting.extract S κ q prover) T) :
    Pr{let r ← (loggedReplayRun xModOrder G hash secret client)}[
      OriginalWin xModOrder G (secret • G) hash r] ≤
        Pr{let z ← ((simulateQ (signingImpl xModOrder G hash secret)
          (replayForgeryReduction (cutoffClient client next T) fallback (secret • G))).run [])}[
          StrongWin xModOrder G (secret • G) hash z.2 z.1.1 z.1.2] +
          (T * per : ℕ) * (2 / (M : ℝ≥0∞)) +
          (1 + (multiplicity * (q + m) : ℝ≥0∞)) / (T : ℝ≥0∞) := by
  have hbudget : ∀ st, IsQueryBoundP
      ((cutoffClient client next T).replays (secret • G) st)
      (fun query => query.isRight = true) (T * per) :=
    cappedReplays_budget (next (secret • G)) per hPer T
  have hcrypto := originalWin_le_reduction xModOrder G hash secret (cutoffClient client next T)
    fallback (T * per) M hbudget hNonces
  have htail := firstAccepting_runCap_tail S κ multiplicity q T hd prover hT
  exact (cutoffWin_le coupled (OriginalWin xModOrder G (secret • G) hash)).trans
    (add_le_add hcrypto (by simpa only [prEvent_norm] using htail))

end FirstAccepting
end DeviceBinding.Signing
