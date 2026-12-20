-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.Perfect

/-!
# Pre-challenge rejection

An entry can have a witness-independent preliminary check. If the check fails, the attempt
consumes a retry but makes no oracle query. The challenge-querying path follows the ordinary
one-round entry, including its response abort and updated cache.
-/

open OracleComp OracleSpec

namespace Socket

variable {H Chal Stmt Wit Commit State Resp Proof : Type} [DecidableEq H] [SampleableType Chal]
  {relB : Stmt → Wit → Bool}

/-- Retry after either rejection, and preserve the cache on a pre-challenge rejection. -/
def EntryProver.fsRunPrepared (ep : EntryProver Stmt Wit Commit State Chal Resp Proof relB)
    (prepare : Stmt → Wit → ProbComp (Option (Commit × State)))
    (hashIn : Stmt → Commit → H) (s : Stmt) (w : Wit) :
    ℕ → OracleComp (unifSpec + (H →ₒ Chal)) (Option Proof)
  | 0 => pure none
  | n + 1 => do
      match ← liftComp (prepare s w) (unifSpec + (H →ₒ Chal)) with
      | none => ep.fsRunPrepared prepare hashIn s w n
      | some (a, st) =>
        let c ← liftM ((unifSpec + (H →ₒ Chal)).query (.inr (hashIn s a)))
        match ← liftComp (ep.ids.respond s w st c) (unifSpec + (H →ₒ Chal)) with
        | some z => pure (some (ep.toProof a c z))
        | none => ep.fsRunPrepared prepare hashIn s w n

/-- A witness-independent preliminary draw selects between skipping and committing. -/
def EntryProver.gatedCommit (ep : EntryProver Stmt Wit Commit State Chal Resp Proof relB)
    (pre : ProbComp Bool) (s : Stmt) (w : Wit) : ProbComp (Option (Commit × State)) := do
  let ready ← pre
  if ready then some <$> ep.ids.commit s w else pure none

theorem run_fsRunPrepared_succ
    (ep : EntryProver Stmt Wit Commit State Chal Resp Proof relB)
    (prepare : Stmt → Wit → ProbComp (Option (Commit × State)))
    (hashIn : Stmt → Commit → H) (s : Stmt) (w : Wit) (n : ℕ) (σ : Cache H Chal) :
    (simulateQ roImpl (ep.fsRunPrepared prepare hashIn s w (n + 1))).run σ =
      (prepare s w >>= fun
        | none => (simulateQ roImpl (ep.fsRunPrepared prepare hashIn s w n)).run σ
        | some x => do
          let y ← (roStep (hashIn s x.1)).run σ
          let oz ← ep.ids.respond s w x.2 y.1
          match oz with
          | some z => pure (some (ep.toProof x.1 y.1 z), y.2)
          | none => (simulateQ roImpl (ep.fsRunPrepared prepare hashIn s w n)).run y.2) := by
  simp only [EntryProver.fsRunPrepared, simulateQ_bind, StateT.run_bind, roImpl_liftComp, bind_map_left]
  refine bind_congr fun prep => ?_
  cases prep with
  | none => rfl
  | some x =>
    obtain ⟨a, st⟩ := x
    simp only [simulateQ_bind, StateT.run_bind, roImpl_liftComp, bind_map_left]
    rw [simulateQ_spec_query]
    refine bind_congr fun y => bind_congr fun oz => ?_
    cases oz <;> simp

/-- If preparation always succeeds with the original commit distribution, the prepared
Fiat–Shamir run coincides with the original proof and cache computation. -/
theorem fsRunPrepared_always_eq (ep : EntryProver Stmt Wit Commit State Chal Resp Proof relB)
    (hashIn : Stmt → Commit → H) (s : Stmt) (w : Wit) (n : ℕ) (σ : Cache H Chal) :
    (simulateQ roImpl (ep.fsRunPrepared (fun s w => some <$> ep.ids.commit s w) hashIn s w n)).run σ =
      (simulateQ roImpl (ep.fsRun hashIn s w n)).run σ := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    rw [run_fsRunPrepared_succ, run_fsRun_succ]
    simp only [bind_map_left, bind_assoc, pure_bind]
    refine bind_congr fun x => bind_congr fun y => bind_congr fun oz => ?_
    cases oz
    · exact ih y.2
    · rfl

/-- Equal preparatory laws imply equal proof and cache laws over any number of attempts. -/
theorem fsRunPrepared_congr (ep : EntryProver Stmt Wit Commit State Chal Resp Proof relB)
    {prep₀ prep₁ : Stmt → Wit → ProbComp (Option (Commit × State))}
    (hashIn : Stmt → Commit → H) (s : Stmt) (w : Wit)
    (h : prep₀ s w =ᵈ prep₁ s w) (n : ℕ) (σ : Cache H Chal) :
    (simulateQ roImpl (ep.fsRunPrepared prep₀ hashIn s w n)).run σ =ᵈ
      (simulateQ roImpl (ep.fsRunPrepared prep₁ hashIn s w n)).run σ := by
  induction n generalizing σ with
  | zero => exact EvalDistEq.rfl
  | succ n ih =>
    rw [run_fsRunPrepared_succ, run_fsRunPrepared_succ]
    refine EvalDistEq.bind h fun prep => ?_
    cases prep with
    | none => exact ih σ
    | some x =>
      refine EvalDistEq.bind_right _ fun y => EvalDistEq.bind_right _ fun oz => ?_
      cases oz
      · exact ih y.2
      · exact EvalDistEq.rfl

/-- The witness-independent pre-challenge check preserves exact cache-level privacy. -/
theorem privPerfect_beforeChallenge (ep : EntryProver Stmt Wit Commit State Chal Resp Proof relB)
    (pre : ProbComp Bool) (hashIn : Stmt → Commit → H) (hwi : WIPerChallenge ep) :
    PrivPerfect (fun s w => relB s w = true)
      (fun s w => ep.fsRunPrepared (ep.gatedCommit pre) hashIn s w ep.tries) := by
  intro s w w' hw hw' σ
  generalize ep.tries = n
  induction n generalizing σ with
  | zero => exact EvalDistEq.rfl
  | succ n ih =>
    rw [run_fsRunPrepared_succ, run_fsRunPrepared_succ]
    simp only [EntryProver.gatedCommit, bind_assoc]
    refine EvalDistEq.bind_right pre fun ready => ?_
    cases ready
    · simpa only [Bool.false_eq_true, ite_false, pure_bind] using ih σ
    · simp only [ite_true, bind_map_left]
      have h := fixChal (ep.ids.commit s w) (ep.ids.commit s w')
        (ep.ids.respond s w) (ep.ids.respond s w') (fun a => (roStep (hashIn s a)).run σ)
        (fun c => hwi s w w' hw hw' c)
      let handle (w : Wit) (t : Commit × (Chal × Cache H Chal) × Option Resp) :
          ProbComp (Option Proof × Cache H Chal) :=
        match t.2.2 with
        | some z => pure (some (ep.toProof t.1 t.2.1.1 z), t.2.1.2)
        | none => (simulateQ roImpl (ep.fsRunPrepared (ep.gatedCommit pre) hashIn s w n)).run t.2.1.2
      have hh := EvalDistEq.bind h (f := handle w) (g := handle w') fun ⟨a, y, oz⟩ => by
        cases oz
        · exact ih y.2
        · exact EvalDistEq.rfl
      simpa only [bind_assoc, pure_bind, handle] using hh

end Socket
