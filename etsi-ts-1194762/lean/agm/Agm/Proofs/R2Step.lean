-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.R2Lift

/-!
# P5.7 Coupling a run with a run under the signing oracle

- `nest_run`, `handler_hash_run`, `handler_env_run`: unfolding equations;
- `hash_step`: a hash step commutes with any map of the environment state;
- `env_step`: an environment step correspondence lifts to the handler;
- `algRunSt_couple`: stepwise correspondence (in distribution) gives the correspondence of whole
  runs, through `simulateQ_nest'`, VCV-io's state projection
  (`evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq`), `loop_sim` and `loop_mapEnv`.
-/

namespace Agm

open OracleComp OracleSpec Star GroupModel.Interaction

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out E : Type} {ER : E → Type}
variable [DecidableEq H] [DecidableEq G]

theorem nest_run {ι κ : Type} {spec : OracleSpec ι} {sp : OracleSpec κ} {S T : Type}
    (h : QueryImpl spec (StateT S (OracleComp sp))) (impl : QueryImpl sp (StateT T ProbComp))
    (q : spec.Domain) (p : S × T) :
    (QueryImpl.nest h impl q).run p = (fun x : (spec.Range q × S) × T => (x.1.1, (x.1.2, x.2))) <$>
      (simulateQ impl ((h q).run p.1)).run p.2 := rfl

section
variable {κ : Type} {sp : OracleSpec κ} [MonadLiftT ProbComp (OracleComp sp)]

theorem handler_hash_run (A : AlgStarSetting F G m Stmt Proof Commit H Out) (env : Env sp G E ER)
    (hh : H) (groups : Groups (Grp G)) (coeffs : Unit → List (List F)) (st : GState F G H env.σ) :
    (handler A env ⟨⟨.hash hh, groups⟩, coeffs⟩).run st = match st.cache (hh, groups ()) with
      | some e => pure (⟨e.chal, fun _ => []⟩, st)
      | none => (liftM ($ᵗ F : ProbComp F) : OracleComp sp F) >>= fun c =>
          pure (⟨c, fun _ => []⟩, { st with
            cache := Function.update st.cache (hh, groups ()) (some ⟨c,
              if groups () = A.groupsOf hh then some (coeffs (), st.basis.length) else none⟩) }) :=
  rfl

theorem handler_env_run (A : AlgStarSetting F G m Stmt Proof Commit H Out) (env : Env sp G E ER)
    (r : E) (groups : Groups (Grp G)) (coeffs : Unit → List (List F)) (st : GState F G H env.σ) :
    (handler A env ⟨⟨.env r, groups⟩, coeffs⟩).run st = (env.step r).run st.envState >>= fun p =>
      pure (⟨p.1.1, fun _ => p.1.2⟩, { st with basis := st.basis ++ p.1.2, envState := p.2 }) :=
  rfl
end

variable {T κ : Type} {spec₂ : OracleSpec κ} (impl₂ : QueryImpl spec₂ (StateT T ProbComp))

theorem hash_step (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (envL : Env unifSpec G E ER) (envR : Env (unifSpec + spec₂) G E ER)
    (fR : envL.σ → envR.σ) (fC : envL.σ → T)
    (hh : H) (groups : Groups (Grp G)) (coeffs : Unit → List (List F))
    (st : GState F G H envL.σ) :
    Prod.map id (fun st : GState F G H envL.σ => (st.mapEnv fR, fC st.envState)) <$>
        (handler A envL ⟨⟨.hash hh, groups⟩, coeffs⟩).run st =
      (QueryImpl.nest (handler A envR) (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂)
        ⟨⟨.hash hh, groups⟩, coeffs⟩).run (st.mapEnv fR, fC st.envState) := by
  rw [nest_run, handler_hash_run, handler_hash_run]
  simp only [GState.mapEnv]
  split
  · simp
  · rw [simulateQ_bind, StateT.run_bind, simulateQ_add_lift_run]
    simp [liftM, monadLift_self]

/-- An environment step correspondence lifts to the handler. -/
theorem env_step (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (envL : Env unifSpec G E ER) (envR : Env (unifSpec + spec₂) G E ER)
    (fR : envL.σ → envR.σ) (fC : envL.σ → T)
    (r : E) (groups : Groups (Grp G)) (coeffs : Unit → List (List F))
    (st : GState F G H envL.σ)
    (henv : (fun p : (ER r × List G) × envL.σ => (p.1, (fR p.2, fC p.2))) <$>
        (envL.step r).run st.envState =
      (fun q : ((ER r × List G) × envR.σ) × T => (q.1.1, (q.1.2, q.2))) <$>
        (simulateQ (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂)
          ((envR.step r).run (fR st.envState))).run (fC st.envState)) :
    Prod.map id (fun st : GState F G H envL.σ => (st.mapEnv fR, fC st.envState)) <$>
        (handler A envL ⟨⟨.env r, groups⟩, coeffs⟩).run st =
      (QueryImpl.nest (handler A envR) (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂)
        ⟨⟨.env r, groups⟩, coeffs⟩).run (st.mapEnv fR, fC st.envState) := by
  rw [nest_run, handler_env_run, handler_env_run]
  simp only [GState.mapEnv, simulateQ_bind, StateT.run_bind, map_bind, simulateQ_pure,
    StateT.run_pure, map_pure]
  let k : (ER r × List G) × envR.σ × T →
      ProbComp (Message (Reply F ER (Req.env (H := H) r)) (Grp G) × GState F G H envR.σ × T) :=
    fun w => pure (⟨w.1.1, fun _ => w.1.2⟩, (GState.mk (st.basis ++ w.1.2) st.cache w.2.1, w.2.2))
  calc _ = ((fun p : (ER r × List G) × envL.σ => (p.1, (fR p.2, fC p.2))) <$>
          (envL.step r).run st.envState) >>= k := by rw [bind_map_left]; rfl
    _ = ((fun q : ((ER r × List G) × envR.σ) × T => (q.1.1, (q.1.2, q.2))) <$>
          (simulateQ (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂)
            ((envR.step r).run (fR st.envState))).run (fC st.envState)) >>= k := by rw [henv]
    _ = _ := by rw [bind_map_left]


variable [DecidableEq F] in
/-- **The coupling of a run with a simulated run**: if every handler step of the run over
`envL` is, after the state map, the nested step of the run over `envR` under
`ofLift + impl₂` (in distribution), the whole runs agree (results and mapped environment
state). -/
theorem algRunSt_couple (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (envL : Env unifSpec G E ER) (envR : Env (unifSpec + spec₂) G E ER)
    (sL0 : envL.σ) (sR0 : envR.σ) (hL : envL.init = pure sL0) (hR : envR.init = pure sR0)
    (fR : envL.σ → envR.σ) (fC : envL.σ → T) (hf : fR sL0 = sR0)
    (hstep : ∀ q (st : GState F G H envL.σ),
      (Prod.map id (fun st : GState F G H envL.σ => (st.mapEnv fR, fC st.envState)) <$>
        (handler A envL q).run st) =ᵈ
        ((QueryImpl.nest (handler A envR) (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂)
          q).run (st.mapEnv fR, fC st.envState)))
    {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp) (gens : List G) :
    ((fun z => (z.1, fR z.2)) <$> algRunSt A envL P inp gens) =ᵈ
      (Prod.fst <$> (simulateQ (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂)
        (algRunSt A envR P inp gens)).run (fC sL0)) := by
  simp only [algRunSt, hL, hR, pure_bind, simulateQ_bind, StateT.run_bind, map_bind]
  rw [simulateQ_nest', bind_map_left]
  simp only [loop_sim, bind_map_left, simulateQ_pure, StateT.run_pure, map_pure]
  have hsim := evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq (handler A envL)
    (QueryImpl.nest (handler A envR) (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂))
    (fun st : GState F G H envL.σ => (st.mapEnv fR, fC st.envState)) hstep
    (P.main ⟨inp, fun _ => gens⟩) ⟨gens, fun _ => none, sL0⟩
  have h0 : (GState.mapEnv fR (⟨gens, fun _ => none, sL0⟩ : GState F G H envL.σ), fC sL0) =
      (⟨gens, fun _ => none, sR0⟩, fC sL0) := by simp [GState.mapEnv, hf]
  simp only [h0] at hsim
  refine EvalDistEq.trans ?_ (hsim.bind_left _)
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun a => ?_
  dsimp only [Prod.map, id]
  rw [← loop_mapEnv A fR, bind_map_left]
  exact EvalDistEq.refl _

section sp
variable {κ' : Type} {sp : OracleSpec κ'} [MonadLiftT ProbComp (OracleComp sp)]

/-- The verifier's loop over any oracles commutes with a map of the environment state. -/
theorem loop_mapEnv_sp (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ σ' : Type}
    (φ : σ → σ') :
    ∀ (n : ℕ) (hs : Fin n → H) (st : GState F G H σ),
      Prod.map id (GState.mapEnv φ) <$> (seqFin fun i => verifyAt (sp := sp) A (hs i)).run st =
        (seqFin fun i => verifyAt (sp := sp) A (hs i)).run (st.mapEnv φ)
  | 0, hs, st => by simp [seqFin]
  | n + 1, hs, st => by
      simp only [seqFin, StateT.run_bind, StateT.run_pure, map_bind]
      have hv : Prod.map id (GState.mapEnv φ) <$> (verifyAt (sp := sp) A (hs 0)).run st =
          (verifyAt (sp := sp) A (hs 0)).run (st.mapEnv φ) := by
        rw [verifyAt_run, verifyAt_run]
        simp only [GState.mapEnv]
        split <;> simp [GState.mapEnv]
      rw [← hv, bind_map_left]
      refine bind_congr fun p => ?_
      have := loop_mapEnv_sp A φ n (fun i => hs i.succ) p.2
      simp only [Prod.map_fst, Prod.map_snd, id]
      rw [← this, bind_map_left]
      simp

variable [DecidableEq F] in
/-- **Two environments related by a state map** give the same run, up to the map. -/
theorem algRunSt_map (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (E1 E2 : Env sp G E ER) (s1 : E1.σ) (s2 : E2.σ) (h1 : E1.init = pure s1)
    (h2 : E2.init = pure s2) (f : E1.σ → E2.σ) (hf : f s1 = s2)
    (hstep : ∀ r σ, (fun p : (ER r × List G) × E1.σ => (p.1, f p.2)) <$> (E1.step r).run σ =
      (E2.step r).run (f σ))
    {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp) (gens : List G) :
    (fun z => (z.1, f z.2)) <$> algRunSt A E1 P inp gens = algRunSt A E2 P inp gens := by
  have hq : ∀ q (st : GState F G H E1.σ), Prod.map id (GState.mapEnv f) <$> (handler A E1 q).run st =
      (handler A E2 q).run (st.mapEnv f) := by
    intro q st
    rcases q with ⟨⟨req, groups⟩, coeffs⟩
    cases req with
    | hash hh =>
        rw [handler_hash_run, handler_hash_run]
        simp only [GState.mapEnv]
        split <;> simp [GState.mapEnv]
    | env r =>
        rw [handler_env_run, handler_env_run]
        simp only [GState.mapEnv]
        rw [← hstep]
        simp [GState.mapEnv]
  have hsim := OracleComp.map_run_simulateQ_eq_of_query_map_eq (handler A E1) (handler A E2)
    (GState.mapEnv f) hq (P.main ⟨inp, fun _ => gens⟩) ⟨gens, fun _ => none, s1⟩
  have h0 : GState.mapEnv f (⟨gens, fun _ => none, s1⟩ : GState F G H E1.σ) =
      ⟨gens, fun _ => none, s2⟩ := by simp [GState.mapEnv, hf]
  rw [h0] at hsim
  simp only [algRunSt, h1, h2, pure_bind, map_bind]
  rw [← hsim, bind_map_left]
  refine bind_congr fun a => ?_
  dsimp only [Prod.map, id]
  rw [← loop_mapEnv_sp A f, bind_map_left]
  simp only [map_pure]
  rfl

end sp
end Agm
