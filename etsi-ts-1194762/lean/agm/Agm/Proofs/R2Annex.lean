-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.R2Step
import Agm.Bbs.Reductions

/-!
# P5.8 R2's coupling: the honest run and the reduction's run under the signing oracle

- `hStep`, `envH`, `track_eq`; `sStep`, `envS`, `sign_eq`: transparent copies of the tracked
  honest environment and of the reduction's environment (state types spelled out);
- `toRState`: the reduction's state seen from the honest one (only the issued `e` with
  `x + e ≠ 0` are cached; `signImpl`'s cache is the honest one);
- `issuerB_gen`: with well-formed issuer parameters `B(m)` reads only the generators;
- `env_couple`: one environment step of the two runs agrees under the state map (exactly);
- `annex_couple`: the two whole runs agree in distribution (`algRunSt_couple`).
-/

namespace Agm.Bbs
open OracleComp OracleSpec Star GroupModel.Interaction

variable {F G Lbl : Type} [Field F] [AddCommGroup G] [Module F G]
variable [DecidableEq F] [DecidableEq G] [DecidableEq Lbl] [SampleableType F]

section copies
variable (ip : IssuerParams F) (x : F) (n0 nh : ℕ) (genLbl : List Lbl) (g : G)
  (t : Fin (n0 + nh) → G)

/-- The honest step on `HState` (a transparent copy of `honestEnv`'s step). -/
noncomputable def hStep : (r : EReq F Lbl) → HState F Lbl →
    ProbComp ((ERep r × List (G × (Option (Fin (n0 + nh)) → F))) × HState F Lbl)
  | .h2c l, st => match st.h2c l with
      | some k => pure ((k, []), st)
      | none => pure ((1 + n0 + st.count, [(tAt t st.slot, unitRow st.slot)]),
          ⟨st.eCache, Function.update st.h2c l (some (1 + n0 + st.count)), st.slot + 1,
            st.count + 1, st.issued⟩)
  | .issue msgs, st => match st.eCache msgs with
      | some e => pure ((if x + e = 0 then none else some e, []), st)
      | none => $ᵗ F >>= fun e => if x + e = 0 then
          pure ((none, []), ⟨Function.update st.eCache msgs (some e), st.h2c, st.slot, st.count,
            st.issued⟩)
        else pure ((some e, [((x + e)⁻¹ • issuerB ip (genVal g t) msgs,
            (x + e)⁻¹ • issuerB ip (fun k => (genRow k : Option (Fin (n0 + nh)) → F)) msgs)]),
          ⟨Function.update st.eCache msgs (some e), st.h2c, st.slot, st.count + 1,
            st.issued ++ [(1 + n0 + st.count, e)]⟩)
  | .coins n, st => $ᵗ (Fin (n + 1)) >>= fun v => pure ((v, []), st)

/-- The tracked honest environment with its state types spelled out. -/
noncomputable abbrev envH : Env unifSpec G (EReq F Lbl) ERep where
  σ := HState F Lbl × List (Option (Fin (n0 + nh)) → F)
  init := pure (⟨fun _ => none, genPos genLbl n0, n0, 0, []⟩,
    (((g, gRow) :: (List.range n0).map fun k => (tAt t k, unitRow k)).map Prod.snd))
  step r p := hStep ip x n0 nh g t r p.1 >>= fun z =>
    pure ((z.1.1, z.1.2.map Prod.fst), (z.2, p.2 ++ z.1.2.map Prod.snd))

omit [DecidableEq G] in
theorem track_eq : (honestEnv ip x n0 nh genLbl).track g t = envH ip x n0 nh genLbl g t := by
  unfold ExplEnv.track envH
  congr 1
  funext r p
  cases r <;> rfl

/-- The reduction's step on `RState` (a transparent copy of `signEnv`'s step). -/
noncomputable def sStep : (r : EReq F Lbl) → RState F Lbl →
    OracleComp (unifSpec + signSpec F G) ((ERep r × List G) × RState F Lbl)
  | .h2c l, st => match st.h2c l with
      | some k => pure ((k, []), st)
      | none => pure ((1 + n0 + st.count, [tAt t st.slot]),
          ⟨st.eCache, Function.update st.h2c l (some (1 + n0 + st.count)), st.issued,
            st.count + 1, st.slot + 1⟩)
  | .issue msgs, st => match st.eCache msgs with
      | some e => pure ((some e, []), st)
      | none => (liftM ((unifSpec + signSpec F G).query (.inr msgs)) :
          OracleComp (unifSpec + signSpec F G) (Option (G × F))) >>= fun res => match res with
        | none => pure ((none, []), st)
        | some (a, e) => pure ((some e, [a]), ⟨Function.update st.eCache msgs (some e), st.h2c,
            st.issued ++ [(1 + n0 + st.count, e)], st.count + 1, st.slot⟩)
  | .coins n, st => (liftM ($ᵗ (Fin (n + 1)) : ProbComp (Fin (n + 1))) :
      OracleComp (unifSpec + signSpec F G) (Fin (n + 1))) >>= fun v => pure ((v, []), st)

/-- The reduction's environment with its state type spelled out. -/
noncomputable abbrev envS : Env (unifSpec + signSpec F G) G (EReq F Lbl) ERep where
  σ := RState F Lbl
  init := pure ⟨fun _ => none, genPos genLbl n0, [], 0, n0⟩
  step r st := sStep n0 nh t r st

omit [Field F] [Module F G] [DecidableEq G] [SampleableType F] in
theorem sign_eq : signEnv (F := F) n0 nh genLbl t = envS n0 nh genLbl t := by
  unfold signEnv envS
  congr 1
  funext r p
  cases r <;> rfl

/-- The reduction's environment state seen from the honest one. -/
def toRState (s : HState F Lbl) : RState F Lbl :=
  ⟨fun ms => match s.eCache ms with
    | some e => if x + e = 0 then none else some e
    | none => none, s.h2c, s.issued, s.count, s.slot⟩

omit [DecidableEq G] in
theorem signImpl_run (gv : ℕ → G) (msgs : List F) (c : List F → Option F) :
    (signImpl ip gv x msgs).run c = match c msgs with
      | some e => pure (if x + e = 0 then none else some ((x + e)⁻¹ • issuerB ip gv msgs, e),
          Function.update c msgs (some e))
      | none => $ᵗ F >>= fun e =>
          pure (if x + e = 0 then none else some ((x + e)⁻¹ • issuerB ip gv msgs, e),
            Function.update c msgs (some e)) := by
  simp only [signImpl, StateT.run]
  split <;> simp [*]

omit [DecidableEq G] in
theorem envH_run (r : EReq F Lbl) (p : HState F Lbl × List (Option (Fin (n0 + nh)) → F)) :
    ((envH ip x n0 nh genLbl g t).step r).run p = hStep ip x n0 nh g t r p.1 >>= fun z =>
      pure ((z.1.1, z.1.2.map Prod.fst), (z.2, p.2 ++ z.1.2.map Prod.snd)) := rfl

omit [Field F] [Module F G] [DecidableEq G] [SampleableType F] in
theorem envS_run (r : EReq F Lbl) (rs : RState F Lbl) :
    ((envS (F := F) (G := G) n0 nh genLbl t).step r).run rs = sStep n0 nh t r rs := rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq Lbl] [SampleableType F] in
/-- With well-formed issuer parameters, `B(m)` reads only the generators. -/
theorem issuerB_gen (hwf : ip.WF n0) (msgs : List F) :
    issuerB ip (genVal g t) msgs = issuerB ip (genVal g fun i : Fin n0 => t (Fin.castAdd nh i)) msgs := by
  have hk : ∀ k ∈ ip.iP1 :: ip.iQ1 :: ip.iH,
      genVal g t k = genVal g (fun i : Fin n0 => t (Fin.castAdd nh i)) k := by
    intro k hk
    obtain ⟨h1, h2⟩ := hwf.2 k hk
    have hk0 : k ≠ 0 := by omega
    simp only [genVal, tAt, hk0, ite_false, show k - 1 < n0 by omega,
      show k - 1 < n0 + nh by omega, dite_true]
    rfl
  unfold issuerB
  rw [hk ip.iP1 (by simp), hk ip.iQ1 (by simp)]
  congr 2
  refine List.map_congr_left fun p hp => ?_
  rw [hk p.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.of_mem_zip hp).1))]

omit [DecidableEq G] in
/-- **One environment step of the coupling**. -/
theorem env_couple (hwf : ip.WF n0) (r : EReq F Lbl) (σ : HState F Lbl × List (Option (Fin (n0 + nh)) → F)) :
    (fun p : (ERep r × List G) × (HState F Lbl × List (Option (Fin (n0 + nh)) → F)) =>
        (p.1, (toRState x p.2.1, p.2.1.eCache))) <$>
      ((envH ip x n0 nh genLbl g t).step r).run σ =
    (fun q : ((ERep r × List G) × RState F Lbl) × (List F → Option F) => (q.1.1, (q.1.2, q.2))) <$>
      (simulateQ (QueryImpl.ofLift unifSpec (StateT (List F → Option F) ProbComp) +
        signImpl ip (genVal g fun i : Fin n0 => t (Fin.castAdd nh i)) x)
        (((envS n0 nh genLbl t).step r).run (toRState x σ.1))).run σ.1.eCache := by
  cases r with
  | h2c l =>
      simp only [StateT.run, hStep, sStep, toRState]
      split <;> rfl
  | issue msgs =>
      rw [envH_run, envS_run]
      rcases hc : σ.1.eCache msgs with _ | e
      · have hR : (toRState x σ.1).eCache msgs = none := by simp [toRState, hc]
        simp only [sStep, hR, hStep, hc, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
          QueryImpl.add_apply_inr, signImpl_run]
        simp only [bind_assoc, pure_bind, map_bind]
        refine bind_congr fun e => ?_
        by_cases hx : x + e = 0
        · simp only [hx, ite_true, map_pure, simulateQ_pure, StateT.run_pure]
          have he : toRState x { σ.1 with eCache := Function.update σ.1.eCache msgs (some e) } =
              toRState x σ.1 := by
            simp only [toRState, RState.mk.injEq, and_true]
            funext ms
            by_cases hm : ms = msgs
            · subst hm; simp [hc, hx]
            · simp [Function.update_of_ne hm]
          rw [← he]
          rfl
        · simp only [hx, ite_false, map_pure, simulateQ_pure, StateT.run_pure, pure_bind,
            List.map_cons, List.map_nil, issuerB_gen ip n0 nh g t hwf]
          congr 3
          simp only [toRState, RState.mk.injEq, and_true]
          funext ms
          by_cases hm : ms = msgs
          · subst hm; simp [hx]
          · simp [Function.update_of_ne hm]
      · by_cases hx : x + e = 0
        · have hR : (toRState x σ.1).eCache msgs = none := by simp [toRState, hc, hx]
          simp only [sStep, hR, hStep, hc, hx, ite_true, simulateQ_bind, StateT.run_bind,
            simulateQ_spec_query, QueryImpl.add_apply_inr, signImpl_run, pure_bind,
            simulateQ_pure, StateT.run_pure, map_pure]
          simp [hc]
        · have hR : (toRState x σ.1).eCache msgs = some e := by simp [toRState, hc, hx]
          simp only [sStep, hR, hStep, hc, hx, simulateQ_pure, StateT.run_pure,
            pure_bind, map_pure]
          rfl
  | coins n =>
      rw [envH_run, envS_run]
      simp only [sStep, simulateQ_bind, StateT.run_bind, simulateQ_add_lift_run, hStep]
      simp

end copies

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type} [DecidableEq H]

/-- **R2's coupling**: the honest run and the reduction's run under the signing oracle agree in
distribution (results, and the reduction's state). -/
theorem annex_couple (ip : IssuerParams F) (x : F) (n0 nh : ℕ) (genLbl : List Lbl) (g : G)
    (t : Fin (n0 + nh) → G) (hwf : ip.WF n0) (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    {Inp : Type} (P : AlgProver F G H (EReq F Lbl) ERep Inp Out) (inp : Inp) (gens : List G) :
    ((fun z => (z.1, toRState x z.2.1)) <$> algRunSt A (envH ip x n0 nh genLbl g t) P inp gens) =ᵈ
      (Prod.fst <$> (simulateQ (QueryImpl.ofLift unifSpec (StateT (List F → Option F) ProbComp) +
        signImpl ip (genVal g fun i : Fin n0 => t (Fin.castAdd nh i)) x)
        (algRunSt A (envS n0 nh genLbl t) P inp gens)).run (fun _ => none)) := by
  refine algRunSt_couple (signImpl ip (genVal g fun i : Fin n0 => t (Fin.castAdd nh i)) x) A
    (envH ip x n0 nh genLbl g t) (envS n0 nh genLbl t) _ _ rfl rfl
    (fun p => toRState x p.1) (fun p => p.1.eCache) rfl (fun q st => ?_) P inp gens
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | hash hh =>
      rw [hash_step (signImpl ip (genVal g fun i : Fin n0 => t (Fin.castAdd nh i)) x) A
        (envH ip x n0 nh genLbl g t) (envS n0 nh genLbl t) (fun p => toRState x p.1)
        (fun p => p.1.eCache) hh groups coeffs st]
  | env r =>
      rw [env_step (signImpl ip (genVal g fun i : Fin n0 => t (Fin.castAdd nh i)) x) A
        (envH ip x n0 nh genLbl g t) (envS n0 nh genLbl t) (fun p => toRState x p.1)
        (fun p => p.1.eCache) r groups coeffs st
        (env_couple ip x n0 nh genLbl g t hwf r st.envState)]

end Agm.Bbs
