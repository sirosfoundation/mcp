-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningLateCoupling

/-! # Suspending Star at a complete prover run

An algorithm over the Star lookup spec invokes its coin handler until it stops
or requests the output of one complete prover pass. A pass returns its output
to the original continuation. Every requested pass counts, including the base
run and alternatives discarded by the local checks or compatibility filter.
-/

namespace DeviceBinding.Signing

open OracleComp OracleSpec Rewinding Star

/-- A scheduled result or one outstanding complete prover pass. -/
inductive LookupCursor (Q α A : Type) where
  | done (output : A)
  | pending (key : Q) (resume : α → OracleComp (unifSpec + rerunSpec Q α) A)

section Generic

variable {Q α A : Type} {M : Type → Type} [Monad M]

/-- Consume coins up to the next lookup without performing the lookup. The suspended
continuation is the one from the unchanged algorithm. -/
def lookupCursor (draw : (n : ℕ) → M (Fin (n + 1))) :
    OracleComp (unifSpec + rerunSpec Q α) A → M (LookupCursor Q α A)
  | .pure a => pure (.done a)
  | .liftBind (.inl n) resume => draw n >>= fun coin => lookupCursor draw (resume coin)
  | .liftBind (.inr key) resume => pure (.pending key resume)

@[simp] theorem lookupCursor_pure (draw : (n : ℕ) → M (Fin (n + 1))) (a : A) :
    lookupCursor (Q := Q) (α := α) draw (pure a) = pure (.done a) := rfl

theorem lookupCursor_coin (draw : (n : ℕ) → M (Fin (n + 1))) (n : ℕ)
    (k : Fin (n + 1) → OracleComp (unifSpec + rerunSpec Q α) A) :
    lookupCursor draw (liftM (OracleSpec.query (spec := unifSpec + rerunSpec Q α) (.inl n)) >>= k) =
      draw n >>= fun coin => lookupCursor draw (k coin) := rfl

theorem lookupCursor_pass (draw : (n : ℕ) → M (Fin (n + 1))) (key : Q)
    (k : α → OracleComp (unifSpec + rerunSpec Q α) A) :
    lookupCursor draw (liftM (OracleSpec.query (spec := unifSpec + rerunSpec Q α) (.inr key)) >>= k) =
      pure (.pending key k) := rfl

/-- Drive the unchanged lookup algorithm using one callback per complete pass.
The outer option reports exhaustion of the pass budget. -/
def runLookupCallbacks (draw : (n : ℕ) → M (Fin (n + 1))) (pass : Q → M α) :
    ℕ → LookupCursor Q α A → ℕ → M (Option A × ℕ)
  | _, .done a, count => pure (some a, count)
  | 0, .pending _ _, count => pure (none, count)
  | fuel + 1, .pending key resume, count => do
      let answer ← pass key
      let next ← lookupCursor draw (resume answer)
      runLookupCallbacks draw pass fuel next (count + 1)

/-- The standard counted interpretation. The caller chooses how to perform one
complete pass, including any external state carried by M. -/
def countLookupCallbacks (draw : (n : ℕ) → M (Fin (n + 1))) (pass : Q → M α) :
    QueryImpl (unifSpec + rerunSpec Q α) (StateT ℕ M)
  | .inl n => fun count => (fun a => (a, count)) <$> draw n
  | .inr q => fun count => (fun a => (a, count + 1)) <$> pass q

variable [LawfulMonad M]

/-- Every suspended callback execution respects the same sequence of lookups, output
and actual count as the standard interpretation when the horizon covers the bound. -/
theorem runLookupCallbacks_eq (draw : (n : ℕ) → M (Fin (n + 1))) (pass : Q → M α)
    (pc : OracleComp (unifSpec + rerunSpec Q α) A) :
    ∀ (fuel count : ℕ), IsQueryBoundP pc (fun q => q.isRight = true) fuel →
      (lookupCursor draw pc >>= fun cursor => runLookupCallbacks draw pass fuel cursor count) =
        (fun z => (some z.1, z.2)) <$> (simulateQ (countLookupCallbacks draw pass) pc).run count := by
  induction pc using OracleComp.inductionOn with
  | pure a =>
      intro fuel count _
      cases fuel <;> simp [runLookupCallbacks]
  | query_bind q next ih =>
      intro fuel count hBound
      rw [isQueryBoundP_query_bind_iff] at hBound
      cases q with
      | inl n =>
          simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false] at hBound
          rw [lookupCursor_coin, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
          simp only [bind_assoc, countLookupCallbacks, StateT.run, bind_map_left, map_bind]
          exact bind_congr fun coin => ih coin fuel count (hBound.2 coin)
      | inr key =>
          simp only [Sum.isRight_inr, ite_true, not_true_eq_false, false_or] at hBound
          cases fuel with
          | zero => exact (Nat.not_lt_zero _ hBound.1).elim
          | succ fuel =>
              rw [lookupCursor_pass, pure_bind, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
              simp only [runLookupCallbacks, countLookupCallbacks, StateT.run, bind_map_left, map_bind]
              exact bind_congr fun answer => ih answer fuel (count + 1) (hBound.2 answer)

end Generic

section Table

variable {Q α A : Type}

def schedulerCoin (n : ℕ) : ProbComp (Fin (n + 1)) := liftM (unifSpec.query n)

private theorem countLookupCallbacks_table (table : Q → α) :
    countLookupCallbacks schedulerCoin (pure ∘ table) = coins (S := ℕ) + counted table := by
  funext q count
  cases q with
  | inl n => rfl
  | inr key =>
      change (fun a => (a, count + 1)) <$> pure (table key) =
        ((fun _ => table key) <$> (modify (· + 1) : StateT ℕ ProbComp Unit)).run count
      simp [StateT.run_map, StateT.run_modify]

/-- With a fixed table, each complete pass is one lookup at exactly the key
requested by Star. This includes log-independent repeats of the same key. -/
theorem runTableCallbacks_eq (table : Q → α) (pc : OracleComp (unifSpec + rerunSpec Q α) A)
    (fuel count : ℕ) (hBound : IsQueryBoundP pc (fun q => q.isRight = true) fuel) :
    (lookupCursor schedulerCoin pc >>= fun cursor =>
      runLookupCallbacks schedulerCoin (pure ∘ table) fuel cursor count) =
      (fun z => (some z.1, z.2)) <$> (simulateQ (coins (S := ℕ) + counted table) pc).run count := by
  rw [runLookupCallbacks_eq schedulerCoin (pure ∘ table) pc fuel count hBound, countLookupCallbacks_table]

end Table

section Horizon

variable {Q α A : Type}

private theorem coinOnly_zero (pc : ProbComp A) :
    IsQueryBoundP (liftComp pc (unifSpec + rerunSpec Q α)) (fun q => q.isRight = true) 0 := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
      rw [liftComp_bind]
      change IsQueryBoundP
        (liftM (OracleSpec.query (spec := unifSpec + rerunSpec Q α) (.inl n)) >>= fun coin =>
          liftComp (next coin) (unifSpec + rerunSpec Q α)) (fun q => q.isRight = true) 0
      rw [isQueryBoundP_query_bind_iff]
      simpa using ih

private theorem lookup_one (key : Q) :
    IsQueryBoundP
      (liftM (OracleSpec.query (spec := unifSpec + rerunSpec Q α) (.inr key)) :
        OracleComp (unifSpec + rerunSpec Q α) α) (fun q => q.isRight = true) 1 := by
  rw [← bind_pure (liftM (OracleSpec.query (spec := unifSpec + rerunSpec Q α) (.inr key)) :
    OracleComp (unifSpec + rerunSpec Q α) α), isQueryBoundP_query_bind_iff]
  simp

/-- Each child consumes at most one lookup, including children rejected by the
round's local test. Removing the drawn element decreases the pool length. -/
private theorem collectCallbacks_budget {C W : Type}
    (child : C → OracleComp (unifSpec + rerunSpec Q α) (Option W))
    (hChild : ∀ c, IsQueryBoundP (child c) (fun q => q.isRight = true) 1) :
    ∀ n r (pool : List C), pool.length = n →
      IsQueryBoundP (collectChildren
        (fun k => liftComp (schedulerCoin k) (unifSpec + rerunSpec Q α))
        child r pool) (fun q => q.isRight = true) n := by
  intro n
  induction n with
  | zero =>
      intro r pool hlen
      obtain rfl := List.length_eq_zero_iff.mp hlen
      simp
  | succ n ih =>
      intro r pool hlen
      cases r with
      | zero => simp
      | succ r =>
          cases pool with
          | nil => simp at hlen
          | cons first tail =>
              rw [collectChildren_cons, show n + 1 = 0 + (1 + n) by omega]
              refine isQueryBoundP_bind (coinOnly_zero (schedulerCoin tail.length)) (fun i _ => ?_)
              refine isQueryBoundP_bind (hChild (first :: tail)[i.val]) (fun reply _ => ?_)
              have hlt : i.val < (first :: tail).length := by simpa using i.isLt
              have hlen' : ((first :: tail).eraseIdx i.val).length = n := by
                rw [List.length_eraseIdx_of_lt hlt, hlen, Nat.succ_sub_one]
              cases reply with
              | none => exact ih _ _ hlen'
              | some witness =>
                  exact (isQueryBoundP_map_iff _ (fun ws => witness :: ws) _).mpr (ih _ _ hlen')

private theorem roundCallbacks_budget {W : Type} (per : ℕ) :
    ∀ {m} (round : Fin m → OracleComp (unifSpec + rerunSpec Q α) (Option W)),
      (∀ i, IsQueryBoundP (round i) (fun q => q.isRight = true) per) →
      IsQueryBoundP (untilFail round) (fun q => q.isRight = true) (m * per) := by
  intro m
  induction m with
  | zero => intro round _; simp [untilFail]
  | succ m ih =>
      intro round hround
      rw [untilFail, Nat.succ_mul, Nat.add_comm (m * per) per]
      refine isQueryBoundP_bind (hround 0) (fun reply _ => ?_)
      cases reply with
      | none => simp
      | some a =>
          exact (isQueryBoundP_map_iff _ _ _).mpr (ih (fun i => round i.succ) (fun i => hround i.succ))

variable {n m : ℕ} {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]

/-- At most one base pass, plus one pass per alternative in each proof's round.
This is a deterministic horizon for the complete-run count, separately from
the smaller unconditional expectation proved for first accepting. -/
theorem starCore_passBudget (acc : (Fin n → Chal) → α → Bool)
    (idx : Fin m → α → Option (Fin n)) (ver : Fin m → α → Chal → Bool) :
    IsQueryBoundP (starCore acc idx ver) (fun q => q.isRight = true)
      (1 + m * (Fintype.card Chal - 1)) := by
  unfold starCore
  rw [← Nat.zero_add (1 + m * (Fintype.card Chal - 1))]
  refine isQueryBoundP_bind (coinOnly_zero _) (fun center _ => ?_)
  refine isQueryBoundP_bind (lookup_one center) (fun base _ => ?_)
  split
  · have hround (i : Fin m) :
        IsQueryBoundP (roundAt idx ver center base i) (fun q => q.isRight = true)
          (Fintype.card Chal - 1) := by
      unfold roundAt
      split
      · rename_i j _
        unfold poolRound
        apply (isQueryBoundP_map_iff _ _ _).mpr
        apply collectCallbacks_budget (child idx ver i center j)
        · intro x
          unfold child
          rw [← Nat.add_zero 1]
          exact isQueryBoundP_bind (lookup_one _) (fun _ _ => isQueryBoundP_pure _ _ _)
        · simp [pool, Finset.card_erase_of_mem]
      · simp
    rw [← Nat.add_zero (m * (Fintype.card Chal - 1))]
    exact isQueryBoundP_bind (roundCallbacks_budget _ _ hround) (fun _ _ => isQueryBoundP_pure _ _ _)
  · simp

/-- The wrapper and final compatibility postfilter issue no extra prover pass. -/
theorem firstAccepting_passBudget {Stmt Proof Commit : Fin m → Type} {H Out : Type}
    (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : Fin m → Socket.PairSlot Chal) (q : ℕ) :
    IsQueryBoundP (Socket.FirstAccepting.alg S κ q) (fun q => q.isRight = true)
      (1 + m * (Fintype.card Chal - 1)) := by
  rw [Socket.FirstAccepting.alg, isQueryBoundP_map_iff,
    Socket.FirstAccepting.core, isQueryBoundP_map_iff]
  exact starCore_passBudget _ _ _

end Horizon

section FirstAccepting

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : Fin m → Socket.PairSlot Chal)

/-- Run the frozen algorithm by complete-pass callbacks on a single table drawn
from the fixed-tape experiment. The deterministic horizon covers every path. -/
noncomputable def firstAcceptingTableCallbacks (q : ℕ) (prover : OracleComp (ProverSpec H Chal) Out) :
    ProbComp (Option (Option (Out × ((i : Fin m) → Proof i))) × ℕ) := do
  let table ← fixedTape.eagerTable (posRun S prover q)
  let cursor ← lookupCursor schedulerCoin (Socket.FirstAccepting.alg S κ q)
  runLookupCallbacks schedulerCoin (pure ∘ table) (1 + m * (Fintype.card Chal - 1)) cursor 0

/-- Substituting callbacks for table lookup preserves the frozen extractor's
full result law, including its actual number of complete prover runs. -/
theorem firstAcceptingTableCallbacks_eq (q : ℕ) (prover : OracleComp (ProverSpec H Chal) Out) :
    firstAcceptingTableCallbacks S κ q prover =ᵈ
      (fun result => (some result.1, result.2)) <$> Socket.FirstAccepting.extract S κ q prover := by
  refine EvalDistEq.trans ?_ ((Socket.FirstAccepting.extract_evalDistEq S κ q prover).map
    (fun result => (some result.1, result.2))).symm
  simp only [firstAcceptingTableCallbacks, map_bind]
  refine EvalDistEq.bind_right _ fun table => ?_
  rw [runTableCallbacks_eq _ _ _ _ (firstAccepting_passBudget S κ q),
    Socket.FirstAccepting.alg_run]

theorem firstAccepting_callbackCount_eq (q : ℕ) (prover : OracleComp (ProverSpec H Chal) Out) :
    Prod.snd <$> firstAcceptingTableCallbacks S κ q prover =ᵈ
      Prod.snd <$> Socket.FirstAccepting.extract S κ q prover := by
  have h := (firstAcceptingTableCallbacks_eq S κ q prover).map Prod.snd
  simpa only [Functor.map_map] using h

end FirstAccepting
end DeviceBinding.Signing
