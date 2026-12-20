-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigest
import DeviceBinding.SigningProver
import DeviceBinding.SigningReplay
import DeviceBinding.CanonicalKeyAverage

/-! # One message-digest table across signing replays

The open computation requests the message digest before each physical signing
request and when verifying the final candidate. All requests are interpreted
by one lazy digest cache. At a fixed digest table the signer agrees with the
existing randomized ECDSA experiment, including both chronological log snapshots.
-/

namespace DeviceBinding.Signing.DigestReplay

open OracleComp OracleSpec

variable {F Msg Point Out : Type} [Field F] [Fintype F] [AddCommGroup Point] [Module F Point]

abbrev Spec (Msg : Type) := Table.Spec Msg BindingDigest

variable (xModOrder : Point → F) (G : Point) (representative : BindingDigest → F) (secret : F)

/-- The signer keeps its chronological log and uses the digest port for every
physical request, including requests first reached during a replay. -/
noncomputable def impl : QueryImpl (SigningSpec F Msg) (StateT (Log F Msg) (OracleComp (Spec Msg)))
  | .inl n => StateT.lift ((Spec Msg).query (.inl n))
  | .inr msg => fun log => do
      let digest ← (Spec Msg).query (.inr msg)
      let reply ← liftComp (randomizedSign xModOrder G secret (representative digest)) (Spec Msg)
      pure (reply, (advanceLog (0, log) msg reply).2)

private theorem fixedCoins {A : Type} (digests : Msg → BindingDigest) (P : ProbComp A) :
    simulateQ (Table.fixed digests) (liftComp P (Spec Msg)) = P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_liftM_query, simulateQ_bind]
    change simulateQ (Table.fixed digests) (liftM ((Spec Msg).query (.inl n))) >>= _ = _
    rw [simulateQ_spec_query]
    exact bind_congr ih

/-- Fixing the shared digest cache recovers the existing randomized signing
handler, with the original messages and returned signatures in the same order. -/
theorem fixedImpl (digests : Msg → BindingDigest) (P : OracleComp (SigningSpec F Msg) Out)
    (log : Log F Msg) :
    simulateQ (Table.fixed digests) ((simulateQ (impl xModOrder G representative secret) P).run log) =
      (simulateQ (signingImpl xModOrder G (representative ∘ digests) secret) P).run log := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure o => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    cases t with
    | inl n =>
      simp only [impl, StateT.run_lift, simulateQ_bind, simulateQ_spec_query, Table.fixed,
        simulateQ_pure, bind_assoc, pure_bind, signingCoins_run, bind_map_left]
      exact bind_congr fun v => ih v log
    | inr msg =>
      have hr : (impl xModOrder G representative secret (.inr msg)).run log =
          ((liftM ((Spec Msg).query (.inr msg)) : OracleComp (Spec Msg) BindingDigest) >>= fun digest =>
            liftComp (randomizedSign xModOrder G secret (representative digest)) (Spec Msg) >>= fun v =>
              pure (v, (advanceLog (0, log) msg v).2)) := rfl
      rw [hr]
      simp only [simulateQ_bind, simulateQ_spec_query, Table.fixed, pure_bind, fixedCoins, simulateQ_pure,
        bind_assoc, signingRequest_run, bind_map_left, Function.comp_apply, advanceLog]
      exact bind_congr fun v => ih v _

/-- Perform the original execution, the replay schedule and the candidate's
final digest read in that order. The original log is taken before the replays. -/
noncomputable def program (client : ReplayClient F Point Msg) :
    OracleComp (Spec Msg) (LoggedOutcome F Point Msg × Option BindingDigest) := do
  let Q := secret • G
  let ((claim, privateState), originalLog) ←
    (simulateQ (impl xModOrder G representative secret) (client.original Q)).run []
  let (_, allLog) ←
    (simulateQ (impl xModOrder G representative secret) (client.replays Q privateState)).run originalLog
  let digest ← match claim with
    | none => pure none
    | some c => some <$> (Spec Msg).query (.inr c.message)
  pure (⟨claim, originalLog, allLog⟩, digest)

/-- The original log, the full replay log and the digest used to score the
candidate agree jointly with the fixed-table experiment. -/
theorem fixedProgram (digests : Msg → BindingDigest) (client : ReplayClient F Point Msg) :
    simulateQ (Table.fixed digests) (program xModOrder G representative secret client) =
      (fun r => (r, r.claim.map (fun c => digests c.message))) <$>
        loggedReplayRun xModOrder G (representative ∘ digests) secret client := by
  unfold program loggedReplayRun
  simp only [simulateQ_bind, fixedImpl, map_bind, map_pure]
  apply bind_congr
  rintro ⟨⟨claim, st⟩, log⟩
  apply bind_congr
  rintro ⟨u, allLog⟩
  cases claim <;> simp [simulateQ_map, Table.fixed]

/-- One finite presampling of the message digests gives the entire adaptive
replay schedule's joint law. A replay-only target message belongs to the same
covered address set as the original and the final verifier. -/
theorem lazyReplay_fixed [DecidableEq Msg] (client : ReplayClient F Point Msg) :
    ∃ keys : List Msg,
      Table.run (fun _ => $ᵗ BindingDigest) (program xModOrder G representative secret client) (fun _ => none) =ᵈ
        (Table.prefill (fun _ => $ᵗ BindingDigest) keys (fun _ => none) >>= fun cache =>
          let digests := fun msg => (cache msg).getD 0
          (fun r => (r, r.claim.map (fun c => digests c.message))) <$>
            loggedReplayRun xModOrder G (representative ∘ digests) secret client) := by
  obtain ⟨keys, hkeys⟩ := Table.finiteKeys (program xModOrder G representative secret client)
  refine ⟨keys, ?_⟩
  simpa only [fixedProgram] using (Table.fixedTable (fun _ => $ᵗ BindingDigest)
    (program xModOrder G representative secret client) keys 0 hkeys).symm

private theorem coinsBudget {A : Type} (P : ProbComp A) :
    IsQueryBoundP (liftComp P (Spec Msg)) (fun t => t.isRight = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_liftM_query, ← Nat.zero_add 0]
    have h : IsQueryBoundP ((Spec Msg).query (.inl n) : OracleComp (Spec Msg) _)
        (fun t => t.isRight = true) 0 := (isQueryBoundP_query_iff _ _ 0).2 (by simp)
    exact isQueryBoundP_bind h (fun a _ => ih a)

/-- Digest queries triggered by the signer are bounded by the number of
physical requests. Draws for randomized signing use only the coin port. -/
theorem signingBudget (P : OracleComp (SigningSpec F Msg) Out) (log : Log F Msg) (s : Nat)
    (h : IsQueryBoundP P (fun t => t.isRight = true) s) :
    IsQueryBoundP ((simulateQ (impl xModOrder G representative secret) P).run log)
      (fun t => t.isRight = true) s := by
  refine IsQueryBoundP.simulateQ_run_StateT_of_step h (fun t st => ?_) log
  cases t with
  | inl n =>
    simp only [impl, StateT.run_lift, Sum.isRight_inl, Bool.false_eq_true, ite_false]
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  | inr msg =>
    simp only [impl, StateT.run, Sum.isRight_inr, ite_true]
    refine isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun digest _ => ?_)
    exact isQueryBoundP_bind (m := 0) (coinsBudget _) (fun _ _ => isQueryBoundP_pure _ _ 0)

open Classical in
/-- The challenge digest is obtained from the same cache as all previous
physical signing requests. Freshness uses the exact candidate message. -/
noncomputable def strongTrial (adv : Point → OracleComp (SigningSpec F Msg) (Msg × Signature F)) :
    OracleComp (Spec Msg) Bool := do
  let Q := secret • G
  let ((message, signature), log) ← (simulateQ (impl xModOrder G representative secret) (adv Q)).run []
  let digest ← (Spec Msg).query (.inr message)
  pure (decide (SignatureValid xModOrder G Q (representative digest) signature.1 signature.2 ∧
    Fresh log message signature))

/-- The random signing key is drawn before the original execution and replays,
while the shared message table is available to their full adaptive schedule. -/
noncomputable def strongProgram (adv : Point → OracleComp (SigningSpec F Msg) (Msg × Signature F)) :
    OracleComp (Spec Msg) Bool := do
  let d ← liftComp (sampleSigningKey F) (Spec Msg)
  strongTrial xModOrder G representative d.val adv

/-- At a fixed message table the exact event is the existing strong forgery
experiment up to the sign of the ECDSA response scalar. -/
theorem fixedStrongProgram (digests : Msg → BindingDigest)
    (adv : Point → OracleComp (SigningSpec F Msg) (Msg × Signature F)) :
    simulateQ (Table.fixed digests) (strongProgram xModOrder G representative adv) =
      strongForgeExperiment xModOrder G (representative ∘ digests) adv := by
  unfold strongProgram
  rw [simulateQ_bind, fixedCoins, strongForgeExperiment_eq]
  apply bind_congr
  intro d
  simp only [strongTrial, strongForgeTrial, simulateQ_bind, fixedImpl, map_eq_bind_pure_comp]
  apply bind_congr
  rintro ⟨⟨message, signature⟩, log⟩
  simp only [simulateQ_spec_query, Table.fixed, pure_bind, simulateQ_pure, StrongWin, Function.comp_apply]
  by_cases h : SignatureValid xModOrder G (d.val • G) (representative (digests message))
    signature.1 signature.2 ∧ Fresh log message signature <;> simp [h]

/-- All replay requests and the final candidate read use one independent ideal
message-digest table, sampled without conditioning on the hidden signing key. -/
theorem lazyStrongProgram_fixed [DecidableEq Msg]
    (adv : Point → OracleComp (SigningSpec F Msg) (Msg × Signature F)) :
    ∃ keys : List Msg,
      Table.run (fun _ => $ᵗ BindingDigest) (strongProgram xModOrder G representative adv) (fun _ => none) =ᵈ
        (Table.prefill (fun _ => $ᵗ BindingDigest) keys (fun _ => none) >>= fun cache =>
          strongForgeExperiment xModOrder G (fun msg => representative ((cache msg).getD 0)) adv) := by
  obtain ⟨keys, hkeys⟩ := Table.finiteKeys (strongProgram xModOrder G representative adv)
  refine ⟨keys, ?_⟩
  simpa only [fixedStrongProgram, Function.comp_def] using (Table.fixedTable (fun _ => $ᵗ BindingDigest)
    (strongProgram xModOrder G representative adv) keys 0 hkeys).symm

/-- A base pass plus all authorized replay passes read at most their combined
physical signing budget plus one digest for the final candidate. -/
theorem strongProgram_budget (adv : Point → OracleComp (SigningSpec F Msg) (Msg × Signature F))
    (s : Nat) (hs : ∀ Q, IsQueryBoundP (adv Q) (fun t => t.isRight = true) s) :
    IsQueryBoundP (strongProgram xModOrder G representative adv) (fun t => t.isRight = true) (s + 1) := by
  unfold strongProgram
  rw [← Nat.zero_add (s + 1)]
  refine isQueryBoundP_bind (coinsBudget _) (fun d _ => ?_)
  unfold strongTrial
  refine isQueryBoundP_bind (signingBudget xModOrder G representative d.val _ [] s (hs _)) (fun out _ => ?_)
  exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
    (fun _ _ => isQueryBoundP_pure _ _ 0)

end DeviceBinding.Signing.DigestReplay
