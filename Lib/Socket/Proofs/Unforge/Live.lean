-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.UnforgeGame
import Star.PosRun.Uniform

/-!
# P1.12 The honest experiment of a phase-2 prover, as a probabilistic computation

* `wrapImpl`: the wrapped oracles of `lean/star` answered in `ProbComp` (coins, and a uniform
  challenge); `wrapImpl_evalDistEq`: under the uniform answer measure this is the same
  distribution (`Star.coin_evalDistEq`, `Star.challenge_evalDistEq`).
* `liveP`: the lazily sampled oracle of `Star.liveRun` (cache and log of fresh inputs) in
  `ProbComp`; `liveRun_wrap`: `liveRun` under `wrapImpl` is `proveVerify` under `liveP`
  (VCV-io's `simulateQ_StateT_compose`).
* `combinedP σ`: the phase-2 prover's oracle as one handler: phase 1's cached answers `σ` as
  fixed answers, fresh queries to `liveP`; `liveP_liftProver_cacheFirst`: `liveP` on the renamed
  `phase2Prover` is `combinedP σ` on the phase-2 program (VCV-io's
  `simulateQ_simulateQ_eq_of_apply`).
-/

open OracleComp OracleSpec

namespace Socket

open Star

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- The wrapped oracles answered in `ProbComp`. -/
def wrapImpl : QueryImpl (FiatShamir.Fork.wrappedSpec Chal) ProbComp := fun t => match t with
  | .inl k => liftM (unifSpec.query k)
  | .inr () => $ᵗ Chal

theorem wrapImpl_evalDistEq [UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _)] {β : Type}
    (oa : OracleComp (FiatShamir.Fork.wrappedSpec Chal) β) : simulateQ wrapImpl oa =ᵈ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simp only [simulateQ_pure]
    exact EvalDistEq.of_forall_prEvent_eq fun p => by classical simp
  | query_bind t f ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases t with k | u
    · exact EvalDistEq.bind (coin_evalDistEq (Chal := Chal) k) fun x => ih x
    · cases u
      exact EvalDistEq.bind (challenge_evalDistEq (Chal := Chal)) fun x => ih x

/-- The lazily sampled oracle of `liveRun`, in `ProbComp`. -/
def liveP : QueryImpl (VSpec H Chal) (StateT (FiatShamir.Fork.SimState Unit H Chal) ProbComp) :=
  fun t => match t with
    | .inl k => StateT.lift (liftM (unifSpec.query k))
    | .inr mc => StateT.mk fun s => match s.1 mc with
      | some v => pure (v, s)
      | none => do
          let v ← $ᵗ Chal
          pure (v, (s.1.cacheQuery mc v, s.2 ++ [mc]))

theorem liveRun_wrap {m : ℕ} {Stmt Proof Commit : Fin m → Type} {Out : Type}
    (S : StarSetting m Stmt Proof Commit H Chal Out) (P : OracleComp (ProverSpec H Chal) Out) :
    simulateQ wrapImpl (liveRun S P) = (simulateQ liveP (proveVerify S P)).run (∅, []) := by
  refine simulateQ_StateT_compose _ _ _ (fun q s => ?_) _ _
  rcases q with k | ⟨u, h⟩
  · simp [FiatShamir.Fork.unifForward, FiatShamir.Fork.wrappedUniformQuery, liveP, wrapImpl]
  · obtain ⟨c, l⟩ := s
    cases hc : c (u, h) with
    | some v => simp [FiatShamir.Fork.roImpl, liveP, hc]
    | none =>
      simp [FiatShamir.Fork.roImpl, FiatShamir.Fork.wrappedChallengeQuery, liveP, hc, wrapImpl]

/-- The phase-2 prover's oracle as one handler. -/
def combinedP (σ : Cache H Chal) :
    QueryImpl (unifSpec + (H →ₒ Chal)) (StateT (FiatShamir.Fork.SimState Unit H Chal) ProbComp) :=
  fun t => match t with
    | .inl k => StateT.lift (liftM (unifSpec.query k))
    | .inr h => match σ h with
      | some c => pure c
      | none => liveP (.inr ((), h))

theorem liveP_liftProver_cacheFirst {α : Type} (σ : Cache H Chal)
    (oa : OracleComp (unifSpec + (H →ₒ Chal)) α) :
    simulateQ liveP (liftProver (simulateQ (cacheFirst σ) oa)) = simulateQ (combinedP σ) oa := by
  unfold liftProver
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := liveP ∘ₛ liftImpl) (fun _ => rfl)]
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa
  rcases t with k | h
  · simp [cacheFirst, liftImpl, combinedP, liveP]
  · cases hσ : σ h with
    | some c => simp [cacheFirst, combinedP, hσ]
    | none => simp [cacheFirst, liftImpl, combinedP, hσ]

end Socket
