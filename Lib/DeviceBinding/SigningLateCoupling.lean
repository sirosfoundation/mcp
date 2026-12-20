-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningLateCutoff

/-! # Exact coupling for a finite replay machine

Each replay transition uses the same live signing handler, initialized with the
previous transition's full log. The capped process is the shared prefix. A
finite full execution continues from that prefix with its remaining budget.
-/

namespace DeviceBinding.Signing

open OracleComp OracleSpec ENNReal Rewinding Star

private abbrev ReplayResult (F Msg : Type) := Option (Signature F) × Log F Msg

section Replays

variable {F Msg State : Type}
variable (step : State → Log F Msg → ProbComp (Option (State ⊕ Signature F) × Log F Msg))

/-- Execute the replay machine with a finite horizon, recording each actual transition. -/
def countedLateReplays : ℕ → State → Log F Msg → ProbComp (ReplayResult F Msg × ℕ)
  | 0, _, log => pure ((none, log), 0)
  | B + 1, st, log => do
      let (reply, log') ← step st log
      match reply with
      | none => pure ((none, log'), 1)
      | some (.inr signature) => pure ((some signature, log'), 1)
      | some (.inl st') =>
          (fun z => (z.1, z.2 + 1)) <$> countedLateReplays B st' log'

/-- Run the common prefix once. Record the capped result before making any
further challenger calls for the full execution. The final field counts
additional replays in the full execution. -/
def jointLateReplays : ℕ → ℕ → State → Log F Msg →
    ProbComp (ReplayResult F Msg × ReplayResult F Msg × ℕ)
  | 0, B, st, log =>
      (fun z => (z.1, (none, log), z.2)) <$> countedLateReplays step B st log
  | T + 1, B, st, log => do
      let (reply, log') ← step st log
      match reply with
      | none => pure ((none, log'), (none, log'), 1)
      | some (.inr signature) => pure ((some signature, log'), (some signature, log'), 1)
      | some (.inl st') =>
          (fun z => (z.1, z.2.1, z.2.2 + 1)) <$> jointLateReplays T B st' log'

theorem jointLateReplays_full (T B : ℕ) (st : State) (log : Log F Msg) :
    (fun z => (z.1, z.2.2)) <$> jointLateReplays step T B st log =
      countedLateReplays step (B + T) st log := by
  induction T generalizing st log with
  | zero => simp [jointLateReplays, Functor.map_map]
  | succ T ih =>
      simp only [jointLateReplays, Nat.add_succ, countedLateReplays, map_bind]
      congr 1
      funext z
      obtain ⟨reply, log'⟩ := z
      rcases reply with _ | (next | signature)
      · simp
      · change ((fun z => (z.1, z.2.2)) <$>
            ((fun z => (z.1, z.2.1, z.2.2 + 1)) <$> jointLateReplays step T B next log')) =
          (fun z => (z.1, z.2 + 1)) <$> countedLateReplays step (B + T) next log'
        rw [← ih next log']
        simp [Functor.map_map]
      · simp

theorem jointLateReplays_capped (T B : ℕ) (st : State) (log : Log F Msg) :
    (fun z => z.2.1) <$> jointLateReplays step T B st log =ᵈ
      Prod.fst <$> countedLateReplays step T st log := by
  induction T generalizing st log with
  | zero =>
      simp only [jointLateReplays, countedLateReplays, Functor.map_map, map_pure]
      rw [map_eq_bind_pure_comp]
      exact EvalDistEq.bind_const _ _
  | succ T ih =>
      simp only [jointLateReplays, countedLateReplays, map_bind]
      refine EvalDistEq.bind_right _ fun z => ?_
      obtain ⟨reply, log'⟩ := z
      rcases reply with _ | (next | signature)
      · simp
      · simpa only [Functor.map_map, Function.comp_def] using ih next log'
      · simp

/-- If the full process executed no more than T additional replays, both
executions have the same signature output and signing log. -/
theorem jointLateReplays_underCap (T B : ℕ) (st : State) (log : Log F Msg)
    (out : ReplayResult F Msg × ReplayResult F Msg × ℕ)
    (h : out ∈ support (jointLateReplays step T B st log)) (hT : out.2.2 ≤ T) :
    out.1 = out.2.1 := by
  induction T generalizing st log out with
  | zero =>
      simp only [jointLateReplays, support_map, Set.mem_image] at h
      obtain ⟨⟨result, n⟩, hr, rfl⟩ := h
      simp only at hT ⊢
      have hn : n = 0 := Nat.eq_zero_of_le_zero hT
      subst n
      clear hT
      cases B with
      | zero => simpa [countedLateReplays] using hr
      | succ B =>
          simp only [countedLateReplays, mem_support_bind_iff] at hr
          obtain ⟨⟨reply, log'⟩, _, hr⟩ := hr
          rcases reply with _ | (next | signature)
          · simp at hr
          · simp only [support_map, Set.mem_image] at hr
            obtain ⟨⟨result', n⟩, _, he⟩ := hr
            simp at he
          · simp at hr
  | succ T ih =>
      simp only [jointLateReplays, mem_support_bind_iff] at h
      obtain ⟨⟨reply, log'⟩, _, h⟩ := h
      rcases reply with _ | (next | signature)
      · simp only [support_pure, Set.mem_singleton_iff] at h
        subst out
        rfl
      · simp only [support_map, Set.mem_image] at h
        obtain ⟨z, hz, rfl⟩ := h
        exact ih next log' z hz (Nat.le_of_succ_le_succ hT)
      · simp only [support_pure, Set.mem_singleton_iff] at h
        subst out
        rfl

end Replays

section Signing

variable {F P Msg : Type} [Field F] [AddCommGroup P] [Module F P] [Fintype F]
variable (xModOrder : P → F) (G : P) (hash : Msg → F) (d : F)
variable (client : LateReplayClient F P Msg)
variable (finished : client.State → Option (Option (Signature F)))
variable (next : P → client.State → OracleComp (SigningSpec F Msg)
  (Option (client.State ⊕ Signature F)))

/-- One complete replay in the live signing experiment. The log gets threaded
through each step, including after the cap has been reached in the full execution. -/
noncomputable def liveReplayStep (st : client.State) (log : Log F Msg) :=
  (simulateQ (signingImpl xModOrder G hash d) (next (d • G) st)).run log

theorem countedLateReplays_run (T : ℕ) (st : client.State) (log : Log F Msg) :
    Prod.fst <$> countedLateReplays (liveReplayStep xModOrder G hash d client next) T st log =
      (simulateQ (signingImpl xModOrder G hash d) (cappedLateReplays (next (d • G)) T st)).run log := by
  induction T generalizing st log with
  | zero => simp [countedLateReplays, cappedLateReplays]
  | succ T ih =>
      simp only [countedLateReplays, liveReplayStep, map_bind, cappedLateReplays, simulateQ_bind, StateT.run_bind]
      congr 1
      funext z
      obtain ⟨reply, log'⟩ := z
      rcases reply with _ | (nextState | signature)
      · simp
      · simpa only [Functor.map_map, Function.comp_def] using ih nextState log'
      · simp

/-- Count the original complete run and every replay driven by the live signing oracle. -/
noncomputable def liveReplayCount (B : ℕ) : ProbComp ℕ := do
  let ((_, st), log) ←
    (simulateQ (signingImpl xModOrder G hash d) (client.original (d • G))).run []
  match finished st with
  | some _ => pure 1
  | none =>
      let (_, n) ← countedLateReplays (liveReplayStep xModOrder G hash d client next) B st log
      pure (n + 1)

/-- The original execution is shared, including its initial log snapshot. -/
noncomputable def liveReplayJoint (T B : ℕ) :
    ProbComp (LateOutcome F P Msg × LateOutcome F P Msg × ℕ) := do
  let ((target, st), log) ←
    (simulateQ (signingImpl xModOrder G hash d) (client.original (d • G))).run []
  match finished st with
  | some result =>
      let out := ⟨target, result, log, log⟩
      pure (out, out, 1)
  | none =>
      let ((full, fullLog), (capped, cappedLog), n) ←
        jointLateReplays (liveReplayStep xModOrder G hash d client next) T B st log
      pure (⟨target, full, log, fullLog⟩, ⟨target, capped, log, cappedLog⟩, n + 1)

/-- The projections are the full live game with horizon B+T, its T-replay
prefix, and the full process's actual count, with agreement below the cap. -/
noncomputable def liveReplayCutoffCoupling (T B : ℕ) :
    ReplayCutoffCoupling
      (lateReplayRun xModOrder G hash d (cutoffLateClient client finished next (B + T)))
      (lateReplayRun xModOrder G hash d (cutoffLateClient client finished next T))
      (liveReplayCount xModOrder G hash d client finished next (B + T)) T where
  joint := liveReplayJoint xModOrder G hash d client finished next T B
  fullLaw := by
    simp only [liveReplayJoint, lateReplayRun, cutoffLateClient, map_bind]
    refine EvalDistEq.bind_right _ fun ⟨⟨target, st⟩, log⟩ => ?_
    cases hfinished : finished st with
    | some result => simp
    | none =>
      simp only [map_bind, map_pure]
      rw [← countedLateReplays_run xModOrder G hash d client next]
      have h := jointLateReplays_full (liveReplayStep xModOrder G hash d client next) T B st log
      rw [← h]
      simp [Functor.map_map]
  cappedLaw := by
    simp only [liveReplayJoint, lateReplayRun, cutoffLateClient, map_bind]
    refine EvalDistEq.bind_right _ fun ⟨⟨target, st⟩, log⟩ => ?_
    cases hfinished : finished st with
    | some result => simp
    | none =>
      simp only [map_bind, map_pure]
      rw [← countedLateReplays_run xModOrder G hash d client next]
      have h := jointLateReplays_capped (liveReplayStep xModOrder G hash d client next) T B st log
      have hm := h.map (fun r => (⟨target, r.1, log, r.2⟩ : LateOutcome F P Msg))
      simpa [Functor.map_map] using hm
  countLaw := by
    simp only [liveReplayJoint, liveReplayCount, map_bind]
    refine EvalDistEq.bind_right _ fun ⟨⟨_, st⟩, log⟩ => ?_
    cases hfinished : finished st with
    | some result => simp
    | none =>
      simp only [map_bind, map_pure]
      rw [← jointLateReplays_full (liveReplayStep xModOrder G hash d client next) T B st log]
      simp [Functor.map_map]
  underCap out ho hcount := by
    simp only [liveReplayJoint, mem_support_bind_iff] at ho
    obtain ⟨⟨⟨target, st⟩, log⟩, _, ho⟩ := ho
    cases hfinished : finished st with
    | some result =>
      simp only [hfinished, support_pure, Set.mem_singleton_iff] at ho
      subst out
      rfl
    | none =>
      simp only [hfinished, mem_support_bind_iff] at ho
      obtain ⟨replays, hr, ho⟩ := ho
      simp only [support_pure, Set.mem_singleton_iff] at ho
      subst out
      have he := jointLateReplays_underCap (liveReplayStep xModOrder G hash d client next) T B st log
        replays hr (Nat.le_of_succ_le hcount)
      obtain ⟨full, capped, n⟩ := replays
      change full = capped at he
      subst capped
      rfl

end Signing

section FirstAccepting

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : Fin m → Socket.PairSlot Chal)
variable {F P Msg : Type} [Field F] [AddCommGroup P] [Module F P] [Fintype F]

/-- End-to-end cutoff for a finite live replay machine. Full and capped clients
execute a shared prefix with the real signer. The remaining extractor interface is
the equality in law of the counted live process and the first-accepting run count. -/
theorem lateOriginalWin_finiteMachine_le (xModOrder : P → F) (G : P) (hash : Msg → F) (secret : F)
    (hG : G ≠ 0) (client : LateReplayClient F P Msg) (fallback : Msg)
    (finished : client.State → Option (Option (Signature F)))
    (next : P → client.State → OracleComp (SigningSpec F Msg)
      (Option (client.State ⊕ Signature F)))
    (multiplicity q T B per M : ℕ) (hd : HashMult S multiplicity)
    (prover : OracleComp (ProverSpec H Chal) Out) (hT : 0 < T)
    (hPer : ∀ st, IsQueryBoundP (next (secret • G) st) (fun query => query.isRight = true) per)
    (hNonces : ∀ message, M ≤ Fintype.card ↥(usableNonces xModOrder G secret (hash message)))
    (hCount : liveReplayCount xModOrder G hash secret client finished next (B + T) =ᵈ
      Prod.snd <$> Socket.FirstAccepting.extract S κ q prover) :
    Pr{let r ← (lateReplayRun xModOrder G hash secret (cutoffLateClient client finished next (B + T)))}[
      LateOriginalWin xModOrder G (secret • G) hash r] ≤
      Pr{let z ← ((simulateQ (signingImpl xModOrder G hash secret)
        (lateForgeryReduction (cutoffLateClient client finished next T) fallback (secret • G))).run [])}[
        StrongWin xModOrder G (secret • G) hash z.2 z.1.1 z.1.2] +
        (T * per : ℕ) * (2 / (M : ℝ≥0∞)) +
        (1 + (multiplicity * (q + m) : ℝ≥0∞)) / (T : ℝ≥0∞) := by
  let hc := liveReplayCutoffCoupling xModOrder G hash secret client finished next T B
  exact lateOriginalWin_cutoff_le S κ xModOrder G hash secret hG
    (cutoffLateClient client finished next (B + T)) fallback finished next multiplicity q T per M
    hd prover hT hPer hNonces
    ⟨hc.joint, hc.fullLaw, hc.cappedLaw, hc.countLaw.trans hCount, hc.underCap⟩

end FirstAccepting
end DeviceBinding.Signing
