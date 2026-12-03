-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningDigestReplay
import DeviceBinding.SigningLateGame
import DeviceBinding.ReplayAuxiliary

/-! # Replay clients that can read the shared digest table

The caller may read a digest explicitly before or after either signing phase.
Signing still keeps its original and all-replay log snapshots. A candidate
reached only after replay is scored at the digest from the same ideal table.
-/

namespace DeviceBinding.Signing.DigestReplay

open OracleComp OracleSpec

variable {F Msg Point Out : Type} [Field F] [Fintype F] [AddCommGroup Point] [Module F Point]

abbrev Access (F Msg : Type) := Spec Msg + (Msg →ₒ Option (Signature F))

variable (xModOrder : Point → F) (G : Point) (representative : BindingDigest → F) (secret : F)

/-- Read digests openly and forward physical signing requests to the same
handler that reads that table internally. -/
noncomputable def accessImpl : QueryImpl (Access F Msg) (StateT (Log F Msg) (OracleComp (Spec Msg)))
  | .inl t => StateT.lift ((Spec Msg).query t)
  | .inr msg => impl xModOrder G representative secret (.inr msg)

/-- Fixing the digest table erases explicit lookups but does not erase any
signing request. Private coins still belong to the same caller. -/
def lowerImpl (digests : Msg → BindingDigest) : QueryImpl (Access F Msg) (OracleComp (SigningSpec F Msg))
  | .inl (.inl n) => (SigningSpec F Msg).query (.inl n)
  | .inl (.inr msg) => pure (digests msg)
  | .inr msg => (SigningSpec F Msg).query (.inr msg)

/-- A fixed digest table gives the identical adaptive physical signer and full
chronological signing log even on a caller with explicit digest queries. -/
theorem access_fixed (digests : Msg → BindingDigest) (P : OracleComp (Access F Msg) Out) (log : Log F Msg) :
    simulateQ (Table.fixed digests) ((simulateQ (accessImpl xModOrder G representative secret) P).run log) =
      (simulateQ (signingImpl xModOrder G (representative ∘ digests) secret)
        (simulateQ (lowerImpl digests) P)).run log := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    rcases t with (n | msg) | msg
    · simp only [accessImpl, lowerImpl, StateT.run_lift, simulateQ_bind, simulateQ_spec_query,
        simulateQ_pure, Table.fixed, bind_assoc, pure_bind]
      exact bind_congr fun v => ih v log
    · simp only [accessImpl, lowerImpl, StateT.run_lift, simulateQ_bind, simulateQ_spec_query,
        simulateQ_pure, Table.fixed, pure_bind]
      exact ih (digests msg) log
    · have h := fixedImpl xModOrder G representative secret digests
        (liftM ((SigningSpec F Msg).query (.inr msg)) : OracleComp (SigningSpec F Msg) _) log
      simp only [simulateQ_spec_query] at h
      simp only [accessImpl, lowerImpl, h, simulateQ_spec_query]
      exact bind_congr fun z => ih z.1 z.2

/-- The state holds the actual initialized replay scheduler, including any
memoized signing addresses or private coins. -/
structure AccessClient (F Point Msg : Type) where
  State : Type
  original : Point → OracleComp (Access F Msg) (Option (LateTarget Point Msg) × State)
  replays : Point → State → OracleComp (Access F Msg) (Option (Signature F))

/-- The same client under a fixed public message-digest table. -/
def AccessClient.fixed (c : AccessClient F Point Msg) (digests : Msg → BindingDigest) : LateReplayClient F Point Msg where
  State := c.State
  original Q := simulateQ (lowerImpl digests) (c.original Q)
  replays Q st := simulateQ (lowerImpl digests) (c.replays Q st)

/-- Keep the complete replay outcome and read the digest of the eventual
strong-forgery candidate, including the fallback when the schedule fails. -/
noncomputable def accessProgram (client : AccessClient F Point Msg) (fallback : Msg) :
    OracleComp (Spec Msg) (LateOutcome F Point Msg × BindingDigest) := do
  let Q := secret • G
  let ((target, state), originalLog) ←
    (simulateQ (accessImpl xModOrder G representative secret) (client.original Q)).run []
  let (signature, allLog) ←
    (simulateQ (accessImpl xModOrder G representative secret) (client.replays Q state)).run originalLog
  let candidate := lateSignatureOutput fallback target signature
  let digest ← (Spec Msg).query (.inr candidate.1)
  pure (⟨target, signature, originalLog, allLog⟩, digest)

/-- Fixing the shared table jointly preserves the candidate, both chronological
logs and the verifier's digest read, even for an output reached only by replay. -/
theorem accessProgram_fixed (client : AccessClient F Point Msg) (fallback : Msg) (digests : Msg → BindingDigest) :
    simulateQ (Table.fixed digests) (accessProgram xModOrder G representative secret client fallback) =
      (fun r => (r, digests (lateSignatureOutput fallback r.target r.signature).1)) <$>
        lateReplayRun xModOrder G (representative ∘ digests) secret (client.fixed digests) := by
  unfold accessProgram lateReplayRun AccessClient.fixed
  simp only [simulateQ_bind, access_fixed, map_bind, map_pure]
  apply bind_congr
  rintro ⟨⟨target, state⟩, log⟩
  apply bind_congr
  rintro ⟨signature, allLog⟩
  simp [Table.fixed]

/-- A single finite digest presampling gives the output law of the complete
lazy replay experiment. The cover includes every explicit and implicit read
of the actual supplied schedule. -/
theorem accessProgram_lazy_fixed [DecidableEq Msg] (client : AccessClient F Point Msg) (fallback : Msg) :
    ∃ keys : List Msg,
      Table.run (fun _ => $ᵗ BindingDigest) (accessProgram xModOrder G representative secret client fallback)
        (fun _ => none) =ᵈ
        (Table.prefill (fun _ => $ᵗ BindingDigest) keys (fun _ => none) >>= fun cache =>
          let digests := fun msg => (cache msg).getD 0
          (fun r => (r, digests (lateSignatureOutput fallback r.target r.signature).1)) <$>
            lateReplayRun xModOrder G (representative ∘ digests) secret (client.fixed digests)) := by
  obtain ⟨keys, hkeys⟩ := Table.finiteKeys (accessProgram xModOrder G representative secret client fallback)
  refine ⟨keys, ?_⟩
  simpa only [accessProgram_fixed] using (Table.fixedTable (fun _ => $ᵗ BindingDigest)
    (accessProgram xModOrder G representative secret client fallback) keys 0 hkeys).symm

omit [Field F] [Fintype F] in
/-- The forwarded signing budget is unchanged by resolving explicit digest
reads. The bound applies to each supplied replay program as well as its base. -/
theorem lower_signingBudget (digests : Msg → BindingDigest) (P : OracleComp (Access F Msg) Out) (s : Nat)
    (h : IsQueryBoundP P (fun t => t.isRight = true) s) :
    IsQueryBoundP (simulateQ (lowerImpl digests) P) (fun t => t.isRight = true) s := by
  refine IsQueryBoundP.simulateQ_of_step h (fun t ht => ?_) (fun t ht => ?_)
  · cases t with
    | inl t => simp at ht
    | inr msg => exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · rcases t with (n | msg) | msg
    · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp)
    · exact isQueryBoundP_pure _ _ 0
    · exact (ht rfl).elim

omit [Field F] [Fintype F] in
/-- Route the generic replay auxiliary port into the common digest and signing
handler, leaving each individual request and its exact bytes intact. -/
def fromOpen (P : OracleComp (SigningSpec F Msg + (Msg →ₒ BindingDigest)) Out) : OracleComp (Access F Msg) Out :=
  simulateQ (spec := SigningSpec F Msg + (Msg →ₒ BindingDigest)) (fun t => match t with
    | .inl (.inl n) => (Access F Msg).query (.inl (.inl n))
    | .inl (.inr msg) => (Access F Msg).query (.inr msg)
    | .inr msg => (Access F Msg).query (.inl (.inr msg))) P

omit [Field F] [Fintype F] in
theorem fromOpen_fixed (digests : Msg → BindingDigest)
    (P : OracleComp (SigningSpec F Msg + (Msg →ₒ BindingDigest)) Out) :
    simulateQ (lowerImpl digests) (fromOpen P) =
      simulateQ (ReplayAuxiliary.resolve (Aux := (Msg →ₒ BindingDigest)) digests) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [fromOpen, simulateQ_bind, simulateQ_spec_query] at ih ⊢
    rcases t with (n | msg) | msg <;> simp only [simulateQ_spec_query, lowerImpl, ReplayAuxiliary.resolve]
    · exact bind_congr ih
    · exact bind_congr ih
    · simp only [pure_bind]
      exact ih (digests msg)

end DeviceBinding.Signing.DigestReplay
