-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.Nest

/-!
# P5.6 Pass-through sampling under the signing oracle; the verifier's loop

- `simulateQ_ofLift_run`: a `ProbComp` simulated by pass-through keeps the state;
- `simulateQ_add_lift_run`: so does a lifted `ProbComp` under `ofLift + impl₂`;
- `verifyAt_sim`, `loop_sim`: the verifier's loop over `unifSpec + spec₂`, simulated by
  `ofLift + impl₂`, is the loop over `unifSpec`, the state of `impl₂` unchanged;
- `loop_mapEnv`: the loop commutes with a map of the environment state.
-/

namespace Agm

open OracleComp OracleSpec Star

variable {T : Type}

theorem simulateQ_ofLift_run {α : Type} (pc : ProbComp α) (t : T) :
    (simulateQ (QueryImpl.ofLift unifSpec (StateT T ProbComp)) pc).run t =
      (fun a => (a, t)) <$> pc := by
  induction pc using OracleComp.inductionOn with
  | pure v => simp
  | query_bind q next ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind, QueryImpl.ofLift_apply]
      simp [ih]

variable {κ : Type} {spec₂ : OracleSpec κ} (impl₂ : QueryImpl spec₂ (StateT T ProbComp))

theorem simulateQ_add_lift_run {α : Type} (pc : ProbComp α) (t : T) :
    (simulateQ (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂)
      (liftM pc : OracleComp (unifSpec + spec₂) α)).run t = (fun a => (a, t)) <$> pc := by
  rw [QueryImpl.simulateQ_add_liftM_left, simulateQ_ofLift_run]

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type}
variable [DecidableEq H] [DecidableEq G]

theorem verifyAt_run {κ' : Type} {sp : OracleSpec κ'} [MonadLiftT ProbComp (OracleComp sp)]
    (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type} (h : H) (st : GState F G H σ) :
    (verifyAt (sp := sp) A h).run st = match st.cache (h, A.groupsOf h) with
      | some e => pure (e.chal, st)
      | none => (liftM ($ᵗ F : ProbComp F) : OracleComp sp F) >>= fun c =>
          pure (c, { st with
            cache := Function.update st.cache (h, A.groupsOf h) (some ⟨c, none⟩) }) := rfl

/-- One verifier query, simulated by `ofLift + impl₂`, is the query over `unifSpec`. -/
theorem verifyAt_sim (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type} (h : H)
    (st : GState F G H σ) (t : T) :
    (simulateQ (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂)
      ((verifyAt (sp := unifSpec + spec₂) A h).run st)).run t =
      (fun p => (p, t)) <$> (verifyAt (sp := unifSpec) A h).run st := by
  rw [verifyAt_run, verifyAt_run]
  split
  · simp
  · rw [simulateQ_bind, StateT.run_bind, simulateQ_add_lift_run]
    simp [liftM, monadLift_self]

/-- **The verifier's loop under the signing oracle** is the loop over `unifSpec`. -/
theorem loop_sim (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type} :
    ∀ (n : ℕ) (hs : Fin n → H) (st : GState F G H σ) (t : T),
      (simulateQ (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂)
        ((seqFin fun i => verifyAt (sp := unifSpec + spec₂) A (hs i)).run st)).run t =
        (fun p => (p, t)) <$> (loop A hs).run st
  | 0, hs, st, t => by simp [loop, seqFin]
  | n + 1, hs, st, t => by
      simp only [loop, seqFin, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
      rw [verifyAt_sim impl₂ A (hs 0) st t, bind_map_left, map_bind]
      refine bind_congr fun p => ?_
      have ih := loop_sim A n (fun i => hs i.succ) p.2 t
      simp only [loop] at ih
      dsimp only
      rw [ih, bind_map_left, map_bind]
      refine bind_congr fun q => ?_
      simp

/-- The environment state with a map applied. -/
def GState.mapEnv {σ σ' : Type} (φ : σ → σ') (st : GState F G H σ) : GState F G H σ' :=
  ⟨st.basis, st.cache, φ st.envState⟩

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] [DecidableEq H] [DecidableEq G] in
@[simp] theorem GState.mapEnv_basis {σ σ' : Type} (φ : σ → σ') (st : GState F G H σ) :
    (st.mapEnv φ).basis = st.basis := rfl

/-- **The loop commutes with a map of the environment state.** -/
theorem loop_mapEnv (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ σ' : Type}
    (φ : σ → σ') :
    ∀ (n : ℕ) (hs : Fin n → H) (st : GState F G H σ),
      Prod.map id (GState.mapEnv φ) <$> (loop A hs).run st = (loop A hs).run (st.mapEnv φ)
  | 0, hs, st => by simp [loop, seqFin]
  | n + 1, hs, st => by
      simp only [loop, seqFin, StateT.run_bind, StateT.run_pure, map_bind]
      have hv : Prod.map id (GState.mapEnv φ) <$> (verifyAt (sp := unifSpec) A (hs 0)).run st =
          (verifyAt (sp := unifSpec) A (hs 0)).run (st.mapEnv φ) := by
        rw [verifyAt_run, verifyAt_run]
        simp only [GState.mapEnv]
        split <;> simp [GState.mapEnv]
      rw [← hv, bind_map_left]
      refine bind_congr fun p => ?_
      have := loop_mapEnv A φ n (fun i => hs i.succ) p.2
      simp only [loop] at this
      simp only [Prod.map_fst, Prod.map_snd, id]
      rw [← this, bind_map_left]
      simp

end Agm
