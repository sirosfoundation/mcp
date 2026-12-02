-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningCutoff
import DeviceBinding.SigningLateReplay

namespace DeviceBinding.Signing

open OracleComp OracleSpec ENNReal Rewinding Star

/-- Each continuation accounts for one additional replay and either continues, fails,
or returns the extracted signature. Exhausting the cap without a signature fails. -/
def cappedLateReplays {F Msg State : Type}
    (next : State → OracleComp (SigningSpec F Msg) (Option (State ⊕ Signature F))) :
    ℕ → State → OracleComp (SigningSpec F Msg) (Option (Signature F))
  | 0, _ => pure none
  | T + 1, st => do
      match ← next st with
      | none => pure none
      | some (.inl st') => cappedLateReplays next T st'
      | some (.inr signature) => pure (some signature)

/-- A cap of T replay callbacks with at most per external signing calls apiece bounds
the total forwarded replay calls by T times per. -/
theorem cappedLateReplays_budget {F Msg State : Type}
    (next : State → OracleComp (SigningSpec F Msg) (Option (State ⊕ Signature F))) (per : ℕ)
    (hstep : ∀ st, IsQueryBoundP (next st) (fun q => q.isRight = true) per) :
    ∀ (T : ℕ) (st : State),
      IsQueryBoundP (cappedLateReplays next T st) (fun q => q.isRight = true) (T * per) := by
  intro T
  induction T with
  | zero =>
      intro st
      exact isQueryBoundP_pure _ _ _
  | succ T ih =>
      intro st
      rw [cappedLateReplays, Nat.succ_mul, Nat.add_comm (T * per) per]
      refine isQueryBoundP_bind (hstep st) (fun reply _ => ?_)
      rcases reply with _ | (_ | _)
      · exact isQueryBoundP_pure _ _ _
      · exact ih _
      · exact isQueryBoundP_pure _ _ _

/-- Preserve the original computation. If it has already determined the result,
return that result without invoking a replay callback. -/
def cutoffLateClient {F P Msg : Type} (client : LateReplayClient F P Msg)
    (finished : client.State → Option (Option (Signature F)))
    (next : P → client.State → OracleComp (SigningSpec F Msg)
      (Option (client.State ⊕ Signature F))) (T : ℕ) : LateReplayClient F P Msg where
  State := client.State
  original := client.original
  replays Q st :=
    match finished st with
    | some result => pure result
    | none => cappedLateReplays (next Q) T st

theorem cutoffLateClient_budget {F P Msg : Type} (client : LateReplayClient F P Msg)
    (finished : client.State → Option (Option (Signature F)))
    (next : P → client.State → OracleComp (SigningSpec F Msg)
      (Option (client.State ⊕ Signature F))) (Q : P) (T per : ℕ)
    (hstep : ∀ st, IsQueryBoundP (next Q st) (fun q => q.isRight = true) per)
    (st : client.State) :
    IsQueryBoundP ((cutoffLateClient client finished next T).replays Q st)
      (fun q => q.isRight = true) (T * per) := by
  cases hfinished : finished st with
  | none => simpa [cutoffLateClient, hfinished] using cappedLateReplays_budget (next Q) per hstep T st
  | some _ => simp [cutoffLateClient, hfinished]

section FirstAccepting

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : Fin m → Socket.PairSlot Chal)
variable {F P Msg : Type} [Field F] [AddCommGroup P] [Module F P] [Fintype F]

/-- At fixed enrolled key, compare the full original-message-fresh game with the
strong forgery reduction run through capped extraction. The coupling supplies the
behavioral correspondence between the signing clients and the first-accepting
extractor's run count, including equality of outcomes whenever the count fits the cap. -/
theorem lateOriginalWin_cutoff_le (xModOrder : P → F) (G : P) (hash : Msg → F) (secret : F)
    (hG : G ≠ 0) (client : LateReplayClient F P Msg) (fallback : Msg)
    (finished : client.State → Option (Option (Signature F)))
    (next : P → client.State → OracleComp (SigningSpec F Msg)
      (Option (client.State ⊕ Signature F)))
    (multiplicity q T per M : ℕ) (hd : HashMult S multiplicity)
    (prover : OracleComp (ProverSpec H Chal) Out) (hT : 0 < T)
    (hPer : ∀ st, IsQueryBoundP (next (secret • G) st) (fun query => query.isRight = true) per)
    (hNonces : ∀ message, M ≤ Fintype.card ↥(usableNonces xModOrder G secret (hash message)))
    (coupled : ReplayCutoffCoupling
      (lateReplayRun xModOrder G hash secret client)
      (lateReplayRun xModOrder G hash secret (cutoffLateClient client finished next T))
      (Prod.snd <$> Socket.FirstAccepting.extract S κ q prover) T) :
    Pr{let r ← (lateReplayRun xModOrder G hash secret client)}[
      LateOriginalWin xModOrder G (secret • G) hash r] ≤
      Pr{let z ← ((simulateQ (signingImpl xModOrder G hash secret)
        (lateForgeryReduction (cutoffLateClient client finished next T) fallback (secret • G))).run [])}[
        StrongWin xModOrder G (secret • G) hash z.2 z.1.1 z.1.2] +
        (T * per : ℕ) * (2 / (M : ℝ≥0∞)) +
        (1 + (multiplicity * (q + m) : ℝ≥0∞)) / (T : ℝ≥0∞) := by
  have hbudget : ∀ st, IsQueryBoundP
      ((cutoffLateClient client finished next T).replays (secret • G) st)
      (fun query => query.isRight = true) (T * per) :=
    cutoffLateClient_budget client finished next (secret • G) T per hPer
  have hcrypto := lateOriginalWin_le_reduction xModOrder G hash secret hG
    (cutoffLateClient client finished next T) fallback (T * per) M hbudget hNonces
  have htail := firstAccepting_runCap_tail S κ multiplicity q T hd prover hT
  exact (cutoffWin_le coupled (LateOriginalWin xModOrder G (secret • G) hash)).trans
    (add_le_add hcrypto (by simpa only [prEvent_norm] using htail))

end FirstAccepting
end DeviceBinding.Signing
