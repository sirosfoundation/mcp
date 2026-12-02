-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.PresentationSigningCoupling

namespace Agm.Bbs

open OracleComp OracleSpec Star GroupModel.Interaction

variable {F G Lbl : Type} [Field F] [AddCommGroup G] [Module F G]
variable [DecidableEq F] [DecidableEq G] [DecidableEq Lbl] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type} [DecidableEq H]

/-- At the signature challenger only the signing queries carry message vectors. -/
def admitsSignArity {F : Type} (L : ℕ) : unifSpec.Domain ⊕ List F → Prop
  | .inl _ => True
  | .inr messages => messages.length = L

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [SampleableType F] in
private theorem admits_lift {α : Type} (L : ℕ) (pc : ProbComp α) :
    AllQueriesSatisfy (liftM pc : OracleComp (unifSpec + signSpec F G) α) (admitsSignArity L) := by
  have hn : AllQueriesSatisfy (liftM pc : OracleComp (unifSpec + signSpec F G) α)
      (fun q => ¬ q.isRight) := by
    apply (isQueryBoundP_zero_iff _ _).mp
    simpa using isQueryBoundP_liftM_isRight (hs := signSpec F G) pc
  exact hn.mono fun q hq => by cases q <;> simp_all [admitsSignArity]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G]
  [DecidableEq Lbl] [SampleableType F] in
/-- A rejected request creates no signature, while the guarded issuance history still records its
failed reply. -/
theorem rejectWrongArity_step (L : ℕ) (env : Env unifSpec G (EReq F Lbl) ERep)
    (messages : List F) (h : messages.length ≠ L) (s : env.σ) (history : List (IssueAttempt F)) :
    ((withIssuanceHistory (rejectWrongArity L env)).step (.issue messages)).run (s, history) =
      pure ((none, []), s, history ++ [⟨messages, none⟩]) := by
  simp [withIssuanceHistory, rejectWrongArity, recordIssue, StateT.run, h]; rfl

omit [DecidableEq Lbl] in
/-- On admitted queries, the fixed-width ingress uses the exact original logged prover run. -/
theorem algRunSt_rejectWrongArity_eq (L : ℕ) (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (env : Env unifSpec G (EReq F Lbl) ERep) {Inp : Type}
    (P : AlgProver F G H (EReq F Lbl) ERep Inp Out) (inp : Inp) (gens : List G)
    (hadmit : AllQueriesSatisfy (P.main ⟨inp, fun _ => gens⟩) (fun q => admitsArity L q.value.data)) :
    algRunSt A (withIssuanceHistory (rejectWrongArity L env)) P inp gens =
      algRunSt A (withIssuanceHistory env) P inp gens := by
  have hsim : simulateQ (handler A (withIssuanceHistory (rejectWrongArity L env)))
        (P.main ⟨inp, fun _ => gens⟩) =
      simulateQ (handler A (withIssuanceHistory env)) (P.main ⟨inp, fun _ => gens⟩) := by
    apply hadmit.simulateQ_eq_of_query_eq
    intro q hq
    rcases q with ⟨⟨req, groups⟩, coeffs⟩
    cases req with
    | hash _ => rfl
    | env e =>
        cases e with
        | h2c _ => rfl
        | coins _ => rfl
        | issue messages =>
            have hm : messages.length = L := hq
            funext s
            change (handler A (withIssuanceHistory (rejectWrongArity L env))
              ⟨⟨.env (.issue messages), groups⟩, coeffs⟩).run s =
              (handler A (withIssuanceHistory env) ⟨⟨.env (.issue messages), groups⟩, coeffs⟩).run s
            rw [handler_env_run, handler_env_run]
            simp [withIssuanceHistory, rejectWrongArity, StateT.run, hm]
  unfold algRunSt
  rw [hsim]

variable (L : ℕ) (A : AlgStarSetting F G m Stmt Proof Commit H Out)
variable (n0 nh : ℕ) (genLbl : List Lbl) (t : Fin (n0 + nh) → G)

private theorem signer_handler_admitted (q : Explained F (Req H (EReq F Lbl)) (Grp G))
    (hq : admitsArity L q.value.data) (s : GState F G H (envS n0 nh genLbl t).σ) :
    AllQueriesSatisfy ((handler A (envS n0 nh genLbl t) q).run s) (admitsSignArity L) := by
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | hash hh =>
      rw [handler_hash_run]
      split
      · exact allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_bind (admits_lift L _) fun _ => allQueriesSatisfy_pure _ _
  | env r =>
      rw [handler_env_run, envS_run]
      refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
      cases r with
      | h2c l =>
          simp only [sStep]
          split <;> exact allQueriesSatisfy_pure _ _
      | coins n =>
          simp only [sStep]
          exact allQueriesSatisfy_bind (admits_lift L _) fun _ => allQueriesSatisfy_pure _ _
      | issue messages =>
          have hm : messages.length = L := hq
          simp only [sStep]
          split
          · exact allQueriesSatisfy_pure _ _
          · rw [allQueriesSatisfy_query_bind_iff]
            refine ⟨hm, fun result => ?_⟩
            cases result <;> exact allQueriesSatisfy_pure _ _

omit [DecidableEq F] in
private theorem signer_verify_admitted {σ : Type} (n : ℕ) (hs : Fin n → H) (s : GState F G H σ) :
    AllQueriesSatisfy
      ((seqFin fun i => verifyAt (sp := unifSpec + signSpec F G) A (hs i)).run s)
      (admitsSignArity L) := by
  induction n generalizing s with
  | zero => simp [seqFin]
  | succ n ih =>
      simp only [seqFin, StateT.run_bind, StateT.run_pure]
      refine allQueriesSatisfy_bind ?_ fun p =>
        allQueriesSatisfy_bind (ih (fun i => hs i.succ) p.2) fun _ => allQueriesSatisfy_pure _ _
      rw [verifyAt_run]
      split
      · exact allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_bind (admits_lift L _) fun _ => allQueriesSatisfy_pure _ _

/-- All signing requests forwarded by the reduction come from admitted requests of the
unchanged prover. -/
theorem algRunSt_signing_admitted {Inp : Type} (P : AlgProver F G H (EReq F Lbl) ERep Inp Out)
    (inp : Inp) (gens : List G)
    (hadmit : AllQueriesSatisfy (P.main ⟨inp, fun _ => gens⟩) (fun q => admitsArity L q.value.data)) :
    AllQueriesSatisfy (algRunSt A (envS n0 nh genLbl t) P inp gens) (admitsSignArity L) := by
  simp only [algRunSt]
  refine allQueriesSatisfy_bind (allQueriesSatisfy_pure _ _) fun σ =>
    allQueriesSatisfy_bind (hadmit.simulateQ_run (signer_handler_admitted L A n0 nh genLbl t) _) fun p =>
      allQueriesSatisfy_bind (signer_verify_admitted L A m _ p.2) fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq G] in
/-- On admitted programs, the genuine fixed-arity signing challenger simulates exactly the
original signing oracle. -/
theorem simulateQ_fixedAritySignImpl_eq (ip : IssuerParams F) (gv : ℕ → G) (x : F)
    {α : Type} (pc : OracleComp (unifSpec + signSpec F G) α)
    (h : AllQueriesSatisfy pc (admitsSignArity ip.iH.length)) :
    simulateQ (QueryImpl.ofLift unifSpec (StateT (List F → Option F) ProbComp) +
      fixedAritySignImpl ip gv x) pc =
    simulateQ (QueryImpl.ofLift unifSpec (StateT (List F → Option F) ProbComp) +
      signImpl ip gv x) pc := by
  apply h.simulateQ_eq_of_query_eq
  intro q hq
  cases q with
  | inl v => rfl
  | inr messages =>
      have hm : messages.length = ip.iH.length := hq
      rw [QueryImpl.add_apply_inr, QueryImpl.add_apply_inr]
      funext s
      change (if messages.length = ip.iH.length then (signImpl ip gv x messages).run s
        else pure (none, s)) = _
      simp only [hm, ite_true]
      rfl

end Agm.Bbs
