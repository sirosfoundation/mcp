-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree.Adaptive
import Socket.Statements.S3Tree

/-!
# P3.4 `privOfChallengeTree`, the perfect half

From a cache `σ`, an attempt of the `μ`-round Fiat–Shamir prover is its rounds against the lazily
sampled oracle (`fsRounds_run`: `adaptRounds` with the oracle's answer at the round's hash input as
the witness-free source, `run_simulateQ_seqDep_stateT`), then the response. With exact witness
indistinguishability for each challenge vector, `adapt_eq` gives the same distribution of
(transcript, response, cache) for two valid witnesses; by induction on the attempts,
**`privPerfectTree`**: `PrivPerfect`.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- Stateful steps over the oracle, run against the lazily sampled oracle, are stateful steps on
(state, cache). -/
theorem run_simulateQ_seqDep_stateT {S : Type} : ∀ {n : ℕ} {β : Fin n → Type}
    (f : (i : Fin n) → StateT S (OracleComp (unifSpec + (H →ₒ Chal))) (β i)) (st : S)
    (σ : Cache H Chal),
    (simulateQ roImpl ((seqDep f).run st)).run σ =
      (fun q => ((q.1, q.2.1), q.2.2)) <$>
        (seqDep (M := StateT (S × Cache H Chal) ProbComp) fun i => StateT.mk fun p =>
          (fun q => (q.1.1, (q.1.2, q.2))) <$> (simulateQ roImpl ((f i).run p.1)).run p.2).run
            (st, σ)
  | 0, _, _, st, σ => by simp [seqDep]
  | n + 1, β, f, st, σ => by
      simp only [seqDep, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure,
        StateT.run_mk, map_bind, bind_map_left, map_pure]
      refine bind_congr fun q => ?_
      rw [run_simulateQ_seqDep_stateT (β := fun i => β i.succ) (fun i => f i.succ)]
      simp only [bind_map_left]

variable {μ : ℕ} {Stmt Wit Resp Proof : Type} {Pre : Fin μ → Type}
  (rp : RoundProver μ Stmt Wit Pre Chal Resp Proof) (hin : (r : Fin μ) → Stmt → Pre r → H)

/-- The oracle's answer at round `r`'s hash input, with the new cache: a witness-free source. -/
def roSource (s : Stmt) : (r : Fin μ) → Pre r → Cache H Chal → ProbComp (Chal × Cache H Chal) :=
  fun r x σ => (roStep (hin r s x)).run σ

theorem fsRounds_run (s : Stmt) (w : Wit) (st : rp.St) (σ : Cache H Chal) :
    (simulateQ roImpl ((rp.fsRounds hin s w).run st)).run σ =
      (fun q => ((q.1, q.2.1), q.2.2)) <$>
        (adaptRounds (fun r => rp.msg r s w) rp.recv (roSource hin s)).run (st, σ) := by
  unfold RoundProver.fsRounds
  rw [run_simulateQ_seqDep_stateT]
  congr 2
  unfold adaptRounds
  congr 1
  funext r
  congr 1
  funext p
  simp only [StateT.run_mk, simulateQ_bind, StateT.run_bind, roImpl_liftComp, bind_map_left,
    map_bind]
  refine bind_congr fun xs => ?_
  rw [simulateQ_spec_query]
  simp only [simulateQ_pure, StateT.run_pure, map_pure, roSource]
  rfl

theorem fsRun_succ_run (s : Stmt) (w : Wit) (j : ℕ) (σ : Cache H Chal) :
    (simulateQ roImpl (rp.fsRun hin s w (j + 1))).run σ =
      (((fun st => ((), st)) <$> rp.init s w) >>= fun d =>
        (adaptRounds (fun r => rp.msg r s w) rp.recv (roSource hin s)).run (d.2, σ) >>= fun p =>
          rp.resp s w p.2.1 >>= fun z => pure (d.1, p.1, z, p.2.2)) >>= fun q =>
      match q.2.2.1 with
      | some z => pure (some (rp.toProof q.2.1 z), q.2.2.2)
      | none => (simulateQ roImpl (rp.fsRun hin s w j)).run q.2.2.2 := by
  simp only [RoundProver.fsRun, simulateQ_bind, StateT.run_bind, roImpl_liftComp, bind_map_left,
    bind_assoc, pure_bind, fsRounds_run]
  refine bind_congr fun st => bind_congr fun p => bind_congr fun oz => ?_
  cases oz <;> simp

/-- **The perfect half of `privOfChallengeTree`.** -/
theorem privPerfectTree (relB : Stmt → Wit → Bool) (hwi : rp.WIPerChallengeT relB) :
    PrivPerfect (fun s w => relB s w = true) (rp.prove hin) := by
  intro s w w' hw hw' σ
  unfold RoundProver.prove
  induction rp.tries generalizing σ with
  | zero =>
    simp only [RoundProver.fsRun]
    exact EvalDistEq.rfl
  | succ j ih =>
    rw [fsRun_succ_run, fsRun_succ_run]
    refine EvalDistEq.bind (adapt_eq _ _ rp.recv (roSource hin s) _ _ _ _ (fun c => ?_) σ)
      fun q => ?_
    · have e : ∀ v : Wit, (((fun st => ((), st)) <$> rp.init s v) >>= fun d =>
          (fixRounds (fun r => rp.msg r s v) rp.recv c).run d.2 >>= fun p =>
            rp.resp s v p.2 >>= fun z => pure (d.1, p.1, z)) =
          (fun a => ((), a.1, a.2)) <$> rp.attemptAt s v c := by
        intro v
        simp only [RoundProver.attemptAt, fixRounds, bind_map_left, map_bind, map_pure]
      rw [e, e]
      exact evalDistEq_map _ (hwi s w w' hw hw' c)
    · obtain ⟨u, tr, oz, σ'⟩ := q
      cases oz with
      | none => exact ih σ'
      | some z => exact EvalDistEq.rfl

end Socket
