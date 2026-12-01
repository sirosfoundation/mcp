-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZKT.Rounds
import Socket.Proofs.ZKT.Hidden

/-!
# P3.12 (S3′_T) Real and forgetting attempts of a `μ`-round prover

A real attempt queries the oracle at its `μ` round inputs; on abort its entries stay in the cache.
The **forgetting attempt** (`eFT`) is the honest execution, programming its transcript (`postT`,
as the simulator does) only when it returns a proof; on abort the remaining real attempts start
again from `σ`. Then any continuation `G` against the lazily sampled oracle.
* `eRealT_succ`: a real attempt is `attemptK` against the oracle, then the continuation `contR`;
* `eFT_eq`: the forgetting attempt is `attemptK` with fresh challenges, then the continuation
  `contFq` (both draw the challenge vector first: `honest_eq`, `attemptK_fresh_eq`);
* `CanAbortT`: an abort is possible for some challenge vector.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]
variable {μ : ℕ} {Stmt Wit Resp Proof : Type} {Pre : Fin μ → Type}
  (rp : RoundProver μ Stmt Wit Pre Chal Resp Proof) (hin : (r : Fin μ) → Stmt → Pre r → H)
  (s : Stmt) (w : Wit)

/-- The state after an attempt with outcome `o`: the proof, and the transcript programmed. -/
def postT (σ : Cache H Chal) :
    Option (((r : Fin μ) → Pre r × Chal) × Resp) → Option Proof × Cache H Chal
  | some (tr, z) => (some (rp.toProof tr z), progAll (fun r => hin r s) σ tr)
  | none => (none, σ)

/-- The real prover with `n` attempts, then the continuation `G`, from cache `σ`. -/
noncomputable def eRealT (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (σ : Cache H Chal) : ProbComp Bool :=
  Prod.fst <$> (simulateQ roImpl (rp.fsRun hin s w n >>= G)).run σ

/-- After an attempt's outcome: the continuation with the proof, or the remaining attempts. -/
noncomputable def contF (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (z : Option Proof × Cache H Chal) : ProbComp Bool :=
  match z.1 with
  | some p => Prod.fst <$> (simulateQ roImpl (G (some p))).run z.2
  | none => eRealT rp hin s w G n z.2

/-- A forgetting attempt, then the real prover with `n` attempts on abort, then `G`. -/
noncomputable def eFT (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (σ : Cache H Chal) : ProbComp Bool :=
  (postT rp hin s σ <$> rp.honestExecution s w) >>= contF rp hin s w G n

/-- The real continuation after an attempt against the oracle. -/
noncomputable def contR (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (q : Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal) : ProbComp Bool :=
  match q.2.2.1 with
  | some z => Prod.fst <$> (simulateQ roImpl (G (some (rp.toProof q.2.1 z)))).run q.2.2.2
  | none => eRealT rp hin s w G n q.2.2.2

/-- The forgetting continuation of an attempt's outcome. -/
noncomputable def contFq (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (σ : Cache H Chal)
    (q : Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal) : ProbComp Bool :=
  contF rp hin s w G n (postT rp hin s σ (q.2.2.1.map fun z => (q.2.1, z)))

/-- An abort is possible. -/
def CanAbortT : Prop := ∃ c, ∃ a ∈ support (rp.attemptAt s w c), a.2 = none

theorem eRealT_succ (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (σ : Cache H Chal) :
    eRealT rp hin s w G (n + 1) σ =
      attemptK rp s σ (roSource hin s) w >>= contR rp hin s w G n := by
  unfold eRealT
  rw [simulateQ_bind, StateT.run_bind, fsRun_succ_run]
  simp only [map_bind, bind_assoc]
  unfold attemptK
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun d => bind_congr fun p => bind_congr fun oz => ?_
  cases oz with
  | some z => simp [contR]
  | none => simp [contR, eRealT]

/-- **The forgetting attempt is the fresh one, forgetting an abort.** -/
theorem eFT_eq (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (σ : Cache H Chal) :
    eFT rp hin s w G n σ =ᵈ
      attemptK rp s σ (freshSrc fun r => hin r s) w >>= contFq rp hin s w G n σ := by
  unfold eFT
  rw [bind_map_left]
  refine (EvalDistEq.bind_left (honest_eq rp s w) _).trans ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_left (attemptK_fresh_eq rp hin s σ w) _).symm
  simp only [bind_assoc, bind_map_left]
  exact EvalDistEq.rfl

end Socket
