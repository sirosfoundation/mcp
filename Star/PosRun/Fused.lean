-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.PosRun

/-!
# 2.1 The positional run as one handler

`posRun` answers the wrapped challenge oracle of the lazily sampled random oracle (`roImpl`) by
position (`posImpl`). For the proofs the two layers are fused into one handler `fusedImpl c` on
`VSpec`, whose state is the oracle state (cache, fresh log) and the fresh-query counter: coins
pass through to `unifSpec`; a cached query returns its cached answer; a fresh query `mc` gets
`posAnswer c t`, is cached, and is appended to the log, and the counter goes up by one.

`run_posImpl_liveRun` is VCV-io's `simulateQ_StateT_StateT_compose` with the per-query bridge
`posImpl_roImpl_bridge`; `posRun_eq` restates `posRun` with the fused handler. The definitions of
`Star/PosRun.lean` are unchanged.
-/

open OracleComp OracleSpec

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

/-- The fused state: VCV-io's oracle state (cache, log of fresh inputs) and the counter. -/
abbrev FState (H Chal : Type) := FiatShamir.Fork.SimState Unit H Chal × ℕ

/-- The lazily sampled oracle with positional fresh answers, as one handler. -/
def fusedImpl [DecidableEq H] [Inhabited Chal] {n : ℕ} (c : Fin n → Chal) :
    QueryImpl (VSpec H Chal) (StateT (FState H Chal) ProbComp) :=
  fun t => match t with
    | .inl k => StateT.lift (liftM (unifSpec.query k))
    | .inr mc => StateT.mk fun s =>
        match s.1.1 mc with
        | some v => pure (v, s)
        | none => pure (posAnswer c s.2,
            ((s.1.1.cacheQuery mc (posAnswer c s.2), s.1.2 ++ [mc]), s.2 + 1))

section bridge

variable [DecidableEq H] [Inhabited Chal] {n : ℕ} (c : Fin n → Chal)

theorem fusedImpl_inl_run (k : ℕ) (s : FState H Chal) :
    (fusedImpl c (.inl k)).run s =
      (fun u => (u, s)) <$> (liftM (unifSpec.query k) : ProbComp (Fin (k + 1))) := by
  simp [fusedImpl]

theorem fusedImpl_inr_run_some (mc : Unit × H) (s : FState H Chal) {v : Chal}
    (h : s.1.1 mc = some v) : (fusedImpl c (.inr mc)).run s = pure (v, s) := by
  simp [fusedImpl, h]

theorem fusedImpl_inr_run_none (mc : Unit × H) (s : FState H Chal) (h : s.1.1 mc = none) :
    (fusedImpl c (.inr mc)).run s = pure (posAnswer c s.2,
      ((s.1.1.cacheQuery mc (posAnswer c s.2), s.1.2 ++ [mc]), s.2 + 1)) := by
  simp [fusedImpl, h]

/-- The per-query bridge: `roImpl` (or `unifForward`) followed by `posImpl c` is `fusedImpl c`. -/
theorem posImpl_roImpl_bridge (t : (VSpec H Chal).Domain)
    (s : FiatShamir.Fork.SimState Unit H Chal) (k : ℕ) :
    (simulateQ (posImpl c) (((FiatShamir.Fork.unifForward Unit H Chal +
        FiatShamir.Fork.roImpl Unit H Chal) t).run s)).run k =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> (fusedImpl c t).run (s, k) := by
  rcases t with k' | mc
  · simp [fusedImpl, FiatShamir.Fork.unifForward, FiatShamir.Fork.wrappedUniformQuery, posImpl]
  · rcases s with ⟨cache, log⟩
    cases h : cache mc with
    | some v =>
        simp [fusedImpl, FiatShamir.Fork.roImpl, h, StateT.run_bind, StateT.run_get]
    | none =>
        simp [fusedImpl, FiatShamir.Fork.roImpl, h, StateT.run_bind, StateT.run_get,
          StateT.run_set, FiatShamir.Fork.wrappedChallengeQuery, posImpl]

/-- **Fusion.** The positional answers of `liveRun` are the fused handler's run of
`proveVerify`, from the empty oracle state. -/
theorem run_posImpl_liveRun (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) (k : ℕ) :
    (simulateQ (posImpl c) (liveRun S P)).run k =
      (fun r => ((r.1, r.2.1), r.2.2)) <$>
        (simulateQ (fusedImpl c) (proveVerify S P)).run ((∅, []), k) :=
  simulateQ_StateT_StateT_compose _ _ _ (posImpl_roImpl_bridge c) _ _ _

end bridge

/-- `posRun` with the fused handler: the output and positions are read from the final oracle
state of the fused run. -/
theorem posRun_eq [DecidableEq H] [Inhabited Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (P : OracleComp (ProverSpec H Chal) Out)
    (q : ℕ) (c : Fin (q + m) → Chal) :
    posRun S P q c = (fun z => runOut S q (z.1, z.2.1)) <$>
      (simulateQ (fusedImpl c) (proveVerify S P)).run ((∅, []), 0) := by
  rw [posRun, run_posImpl_liveRun, Functor.map_map]

end Star
