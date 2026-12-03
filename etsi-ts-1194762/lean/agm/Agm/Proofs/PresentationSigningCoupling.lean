-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.IssuanceHistory
import Agm.Bbs.PresentationForgery

namespace Agm

open OracleComp OracleSpec Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out E : Type} {ER : E → Type}
variable [DecidableEq H] [DecidableEq G] [DecidableEq F]

/-- The same run retains the verifier result, public environment state and the
external signing cache jointly, including a history stored in the environment. -/
theorem algRunSt_couple_joint {T κ : Type} {spec₂ : OracleSpec κ}
    (impl₂ : QueryImpl spec₂ (StateT T ProbComp))
    (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (envL : Env unifSpec G E ER) (envR : Env (unifSpec + spec₂) G E ER)
    (sL0 : envL.σ) (sR0 : envR.σ) (hL : envL.init = pure sL0) (hR : envR.init = pure sR0)
    (fR : envL.σ → envR.σ) (fC : envL.σ → T) (hf : fR sL0 = sR0)
    (hstep : ∀ q (st : GState F G H envL.σ),
      (Prod.map id (fun st : GState F G H envL.σ => (st.mapEnv fR, fC st.envState)) <$>
        (handler A envL q).run st) =ᵈ
        ((QueryImpl.nest (handler A envR) (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂)
          q).run (st.mapEnv fR, fC st.envState)))
    {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp) (gens : List G) :
    ((fun z => ((z.1, fR z.2), fC z.2)) <$> algRunSt A envL P inp gens) =ᵈ
      (simulateQ (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂)
        (algRunSt A envR P inp gens)).run (fC sL0) := by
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
  refine EvalDistEq.bind_congr_of_support _ fun p hp => ?_
  have henv := (loop_keep A m _ a.2 p.1 p.2 hp).2
  dsimp only [Prod.map, id, GState.mapEnv]
  rw [henv]
  rfl

/-- A coupling that retains the external challenger's final state. The verifier preserves it
and its random-oracle samples do not invoke the external oracle. -/
theorem algRunSt_couple_external {T κ : Type} {spec₂ : OracleSpec κ}
    (impl₂ : QueryImpl spec₂ (StateT T ProbComp))
    (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (envL : Env unifSpec G E ER) (envR : Env (unifSpec + spec₂) G E ER)
    (sL0 : envL.σ) (sR0 : envR.σ) (hL : envL.init = pure sL0) (hR : envR.init = pure sR0)
    (fR : envL.σ → envR.σ) (fC : envL.σ → T) (hf : fR sL0 = sR0)
    (hstep : ∀ q (st : GState F G H envL.σ),
      (Prod.map id (fun st : GState F G H envL.σ => (st.mapEnv fR, fC st.envState)) <$>
        (handler A envL q).run st) =ᵈ
        ((QueryImpl.nest (handler A envR) (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂)
          q).run (st.mapEnv fR, fC st.envState)))
    {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp) (gens : List G) :
    ((fun z => (z.1, fC z.2)) <$> algRunSt A envL P inp gens) =ᵈ
      ((fun z => (z.1.1, z.2)) <$> (simulateQ (QueryImpl.ofLift unifSpec (StateT T ProbComp) + impl₂)
        (algRunSt A envR P inp gens)).run (fC sL0)) := by
  have joint := algRunSt_couple_joint impl₂ A envL envR sL0 sR0 hL hR fR fC hf hstep P inp gens
  simpa only [Functor.map_map, Function.comp_def] using
    (joint.map (fun p => (p.1.1, p.2)))

end Agm

namespace Agm.Bbs

open OracleComp OracleSpec GroupModel.Interaction

variable {F G Lbl : Type} [Field F] [AddCommGroup G] [Module F G]
variable [DecidableEq F] [DecidableEq G] [DecidableEq Lbl] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type} [DecidableEq H]

/-- The signer in the external chosen-message game has exactly the honest run's final
lazy-signing cache, jointly with the original prover's output and extraction. -/
theorem annex_signCache_couple (ip : IssuerParams F) (x : F) (n0 nh : ℕ) (genLbl : List Lbl)
    (g : G) (t : Fin (n0 + nh) → G) (hwf : ip.WF n0) (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    {Inp : Type} (P : AlgProver F G H (EReq F Lbl) ERep Inp Out) (inp : Inp) (gens : List G) :
    ((fun z => (z.1, z.2.1.eCache)) <$> algRunSt A (envH ip x n0 nh genLbl g t) P inp gens) =ᵈ
      ((fun z => (z.1.1, z.2)) <$> (simulateQ
        (QueryImpl.ofLift unifSpec (StateT (List F → Option F) ProbComp) +
          signImpl ip (genVal g fun i : Fin n0 => t (Fin.castAdd nh i)) x)
        (algRunSt A (envS n0 nh genLbl t) P inp gens)).run (fun _ => none)) := by
  let signer := signImpl ip (genVal g fun i : Fin n0 => t (Fin.castAdd nh i)) x
  refine algRunSt_couple_external signer A (envH ip x n0 nh genLbl g t) (envS n0 nh genLbl t)
    _ _ rfl rfl (fun p => toRState x p.1) (fun p => p.1.eCache) rfl (fun q st => ?_) P inp gens
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | hash hh =>
      rw [hash_step signer A (envH ip x n0 nh genLbl g t) (envS n0 nh genLbl t)
        (fun p => toRState x p.1) (fun p => p.1.eCache) hh groups coeffs st]
  | env r =>
      rw [env_step signer A (envH ip x n0 nh genLbl g t) (envS n0 nh genLbl t)
        (fun p => toRState x p.1) (fun p => p.1.eCache) r groups coeffs st
        (env_couple ip x n0 nh genLbl g t hwf r st.envState)]

end Agm.Bbs
