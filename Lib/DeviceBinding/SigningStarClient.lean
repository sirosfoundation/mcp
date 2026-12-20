-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningStarSchedule

namespace DeviceBinding.Signing

open OracleComp OracleSpec Rewinding Star

section Client

variable {F P Msg Key Answer Out Memo : Type}

/-- The scheduler's own coin is a private coin in the live signing experiment. -/
def signingScheduleCoin (n : ℕ) : OracleComp (SigningSpec F Msg) (Fin (n + 1)) :=
  liftM (unifSpec.query n)

private theorem signingScheduleCoin_budget (n : ℕ) :
    IsQueryBoundP (signingScheduleCoin (F := F) (Msg := Msg) n)
      (fun q => q.isRight = true) 0 := by
  change IsQueryBoundP
    (liftM (OracleSpec.query (spec := SigningSpec F Msg) (.inl n)) :
      OracleComp (SigningSpec F Msg) (Fin (n + 1))) (fun q => q.isRight = true) 0
  rw [← bind_pure (liftM (OracleSpec.query (spec := SigningSpec F Msg) (.inl n)) :
    OracleComp (SigningSpec F Msg) (Fin (n + 1))), isQueryBoundP_query_bind_iff]
  simp

/-- Preparing the next callback does not forward any signing call. -/
theorem lookupCursor_signingBudget (pc : OracleComp (unifSpec + rerunSpec Key Answer) Out) :
    IsQueryBoundP (lookupCursor (signingScheduleCoin (F := F) (Msg := Msg)) pc)
      (fun q => q.isRight = true) 0 := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q next ih =>
      cases q with
      | inl n =>
          rw [lookupCursor_coin, ← Nat.zero_add 0]
          exact isQueryBoundP_bind (signingScheduleCoin_budget n) (fun coin _ => ih coin)
      | inr key =>
          rw [lookupCursor_pass]
          simp

/-- Auxiliary prover state travels alongside the scheduler. It can hold the frozen
prover tape and a replay signing memo shared by the original run and every pass. -/
abbrev SigningCursorState (Key Answer Out Memo : Type) := Memo × LookupCursor Key Answer Out

def signingCursorFinished (recover : Out → Option (Signature F))
    (st : SigningCursorState Key Answer Out Memo) : Option (Option (Signature F)) :=
  match st.2 with
  | .done out => some (recover out)
  | .pending _ _ => none

/-- One complete pass at the requested key against the live signing oracle.
After the pass, advance through the scheduler's private coins to its next decision. -/
def signingCursorNext
    (pass : P → Key → Memo → OracleComp (SigningSpec F Msg) (Answer × Memo))
    (recover : Out → Option (Signature F))
    (Q : P) (st : SigningCursorState Key Answer Out Memo) :
    OracleComp (SigningSpec F Msg) (Option (SigningCursorState Key Answer Out Memo ⊕ Signature F)) :=
  match st.2 with
  | .done _ => pure none
  | .pending key resume => do
      let (answer, memo) ← pass Q key st.1
      let cursor ← lookupCursor signingScheduleCoin (resume answer)
      match cursor with
      | .done out => pure ((recover out).map Sum.inr)
      | .pending c k => pure (some (.inl (memo, .pending c k)))

/-- The wrapper adds no signing query to the one complete pass it runs. -/
theorem signingCursorNext_budget
    (pass : P → Key → Memo → OracleComp (SigningSpec F Msg) (Answer × Memo))
    (recover : Out → Option (Signature F)) (Q : P) (per : ℕ)
    (hPass : ∀ key memo, IsQueryBoundP (pass Q key memo) (fun q => q.isRight = true) per)
    (state : SigningCursorState Key Answer Out Memo) :
    IsQueryBoundP (signingCursorNext pass recover Q state) (fun q => q.isRight = true) per := by
  obtain ⟨memo, cursor⟩ := state
  cases cursor with
  | done _ => simp [signingCursorNext]
  | pending key resume =>
      unfold signingCursorNext
      rw [← Nat.add_zero per]
      refine isQueryBoundP_bind (hPass key memo) (fun z _ => ?_)
      rw [show (0 : ℕ) = 0 + 0 from rfl]
      refine isQueryBoundP_bind (lookupCursor_signingBudget (resume z.1)) (fun cursor _ => ?_)
      cases cursor <;> simp

/-- First sample the centre and perform exactly one original pass. Its public target
is fixed from that run, independently of any later extraction result. -/
def signingCursorOriginal
    (init : P → OracleComp (SigningSpec F Msg) Memo)
    (centre : OracleComp (SigningSpec F Msg) Key)
    (pass : P → Key → Memo → OracleComp (SigningSpec F Msg) (Answer × Memo))
    (target : Key → Answer → Option (LateTarget P Msg))
    (rest : Key → Answer → OracleComp (unifSpec + rerunSpec Key Answer) Out) (Q : P) :
    OracleComp (SigningSpec F Msg) (Option (LateTarget P Msg) × SigningCursorState Key Answer Out Memo) := do
  let memo ← init Q
  let key ← centre
  let (answer, memo) ← pass Q key memo
  let cursor ← lookupCursor signingScheduleCoin (rest key answer)
  pure (target key answer, (memo, cursor))

end Client

section FirstAccepting

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : Fin m → Socket.PairSlot Chal)

/-- The untouched continuation of the frozen algorithm after the unique base lookup. -/
noncomputable def firstAcceptingAfterBase (q : ℕ) (centre : Fin (q + m) → Chal)
    (base : RunOut m q Out) : OracleComp (LookupSpec (q + m) Chal (RunOut m q Out))
      (Option (Out × ((i : Fin m) → Proof i))) := do
  let retained ← if accRun S centre base then do
      let attempts ← untilFail (roundAt (fun i r => r.idx i) (verRun S) centre base)
      pure (attempts.map fun attempts => (centre, base, attempts))
    else pure none
  pure ((retained.filter (Socket.FirstAccepting.keep (fun i r => r.idx i) (fun i => (κ i).compat))).map
    (algOut S))

/-- The first frozen lookup is the original run; every lookup in the continuation
belongs to the replay phase, including failed local alternatives. -/
theorem firstAccepting_alg_split (q : ℕ) :
    Socket.FirstAccepting.alg S κ q = (do
      let centre ← liftComp ($ᵗ (Fin (q + m) → Chal)) (LookupSpec (q + m) Chal (RunOut m q Out))
      let base ← look centre
      firstAcceptingAfterBase S κ q centre base) := by
  simp only [Socket.FirstAccepting.alg, Socket.FirstAccepting.core, starCore,
    firstAcceptingAfterBase, Function.comp_def, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext centre
  congr 1
  funext base
  by_cases acc : accRun S centre base = true <;> simp [acc]

variable {F P Msg Memo : Type}

/-- Use a real pass for the original centre and every subsequent scheduler lookup.
The caller supplies the memoized prover-pass implementation and the deterministic
conversion from a retained pair to its extracted signature. -/
noncomputable def firstAcceptingSigningClient (q horizon : ℕ)
    (init : P → OracleComp (SigningSpec F Msg) Memo)
    (pass : P → (Fin (q + m) → Chal) → Memo →
      OracleComp (SigningSpec F Msg) (RunOut m q Out × Memo))
    (target : (Fin (q + m) → Chal) → RunOut m q Out → Option (LateTarget P Msg))
    (recover : Option (Out × ((i : Fin m) → Proof i)) → Option (Signature F)) :
    LateReplayClient F P Msg where
  State := SigningCursorState (Fin (q + m) → Chal) (RunOut m q Out)
    (Option (Out × ((i : Fin m) → Proof i))) Memo
  original := signingCursorOriginal init
    (liftComp ($ᵗ (Fin (q + m) → Chal)) (SigningSpec F Msg))
    pass target (firstAcceptingAfterBase S κ q)
  replays Q st :=
    match signingCursorFinished recover st with
    | some result => pure result
    | none => cappedLateReplays (signingCursorNext pass recover Q) horizon st

theorem firstAcceptingSigningClient_is_cutoff (q horizon : ℕ)
    (init : P → OracleComp (SigningSpec F Msg) Memo)
    (pass : P → (Fin (q + m) → Chal) → Memo →
      OracleComp (SigningSpec F Msg) (RunOut m q Out × Memo))
    (target : (Fin (q + m) → Chal) → RunOut m q Out → Option (LateTarget P Msg))
    (recover : Option (Out × ((i : Fin m) → Proof i)) → Option (Signature F)) :
    cutoffLateClient (firstAcceptingSigningClient S κ q horizon init pass target recover)
      (signingCursorFinished recover) (signingCursorNext pass recover) horizon =
      firstAcceptingSigningClient S κ q horizon init pass target recover := rfl

end FirstAccepting
end DeviceBinding.Signing
