-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.KeyedUnforge
import Agm.Proofs.SigningKeyRecovery

/-! # The external issuance budget of the typed presentation run -/
namespace Agm.Bbs

open OracleComp OracleSpec Star GroupModel.Interaction

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

private theorem privateCoins_noSign {F G α : Type} (pc : ProbComp α) :
    IsQueryBoundP (liftM pc : OracleComp (SignPort F G) α) (fun q => q.isRight = true) 0 := by
  induction pc using OracleComp.inductionOn with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind q next ih =>
    change IsQueryBoundP ((liftM ((SignPort F G).query (.inl q)) : OracleComp (SignPort F G) _) >>= fun a => liftM (next a)) _ _
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp), fun a => ih a⟩

variable {F G H Lbl Out Input : Type} {L m : Nat} {Raw : Fin L → Type}
variable {Stmt Proof Commit : Fin m → Type}
variable [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable [DecidableEq H] [DecidableEq G] [DecidableEq F] [DecidableEq Lbl]
variable (enc : (j : Fin L) → Raw j → F)
variable (A : AlgStarSetting F G m Stmt Proof Commit H Out)

omit [Field F] [Module F G] [SampleableType F] [DecidableEq G] in
private theorem envBudget (n0 nh : Nat) (genLbl : List Lbl) (t : Fin (n0 + nh) → G)
    (r : EReq F Lbl) (st : RState F Lbl) :
    IsQueryBoundP (((rejectWrongArity L (envS n0 nh genLbl t)).step r).run st)
      (fun q => q.isRight = true) (if r matches .issue _ then 1 else 0) := by
  cases r with
  | h2c l =>
    simp only [rejectWrongArity, envS, sStep, StateT.run]
    split <;> exact isQueryBoundP_pure _ _ _
  | coins n =>
    simp only [rejectWrongArity, envS, sStep, StateT.run]
    exact isQueryBoundP_bind (privateCoins_noSign _) (fun _ _ => isQueryBoundP_pure _ _ 0)
  | issue msgs =>
    by_cases hw : msgs.length = L
    · simp only [rejectWrongArity, envS, sStep, StateT.run, hw, ite_true]
      split
      · exact isQueryBoundP_pure _ _ _
      · refine isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)) ?_
        intro res _
        cases res <;> exact isQueryBoundP_pure _ _ _
    · simp only [rejectWrongArity, StateT.run, hw, ite_false]
      exact isQueryBoundP_pure _ _ _

/-- Each typed issuance request can forward at most one external signing call. -/
theorem rawGameHandler_issuerBudget (n0 nh : Nat) (genLbl : List Lbl) (t : Fin (n0 + nh) → G)
    (q : (RawSpec F G H Lbl enc).Domain) (st : GState F G H (RState F Lbl × List (RawIssueAttempt Raw F))) :
    IsQueryBoundP ((rawGameHandler enc A (rejectWrongArity L (envS n0 nh genLbl t)) q).run st)
      (fun q => q.isRight = true) (if isIssueReq (q.value.data.encoded enc) = true then 1 else 0) := by
  unfold rawGameHandler
  rw [← Nat.add_zero (if isIssueReq (q.value.data.encoded enc) = true then 1 else 0)]
  refine isQueryBoundP_bind ?_ (fun _ _ => isQueryBoundP_pure _ _ 0)
  rcases q with ⟨⟨r, gs⟩, cs⟩
  cases r with
  | hash h =>
    rw [show encodeExplained enc ⟨⟨RawRequest.hash h, gs⟩, cs⟩ = ⟨⟨.hash h, gs⟩, cs⟩ from rfl, handler_hash_run]
    cases hh : st.cache (h, gs ())
    · simp only [GState.mapEnv, hh]
      exact isQueryBoundP_bind (privateCoins_noSign _) (fun _ _ => isQueryBoundP_pure _ _ 0)
    · simp only [GState.mapEnv, hh]
      exact isQueryBoundP_pure _ _ _
  | issue v =>
    rw [show encodeExplained enc ⟨⟨RawRequest.issue v, gs⟩, cs⟩ = ⟨⟨.env (.issue (encodeVector enc v)), gs⟩, cs⟩ from rfl,
      handler_env_run]
    exact isQueryBoundP_bind (m := 0) (envBudget (L := L) _ _ _ _ (.issue (encodeVector enc v)) st.envState.1)
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  | h2c l =>
    rw [show encodeExplained enc ⟨⟨RawRequest.h2c l, gs⟩, cs⟩ = ⟨⟨.env (.h2c l), gs⟩, cs⟩ from rfl, handler_env_run]
    exact isQueryBoundP_bind (m := 0) (envBudget (L := L) _ _ _ _ (.h2c l) st.envState.1)
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  | coins n =>
    rw [show encodeExplained enc ⟨⟨RawRequest.coins n, gs⟩, cs⟩ = ⟨⟨.env (.coins n), gs⟩, cs⟩ from rfl, handler_env_run]
    exact isQueryBoundP_bind (m := 0) (envBudget (L := L) _ _ _ _ (.coins n) st.envState.1)
      (fun _ _ => isQueryBoundP_pure _ _ 0)

omit [DecidableEq F] in
private theorem verifyAt_noSign {σ : Type} (h : H) (st : GState F G H σ) :
    IsQueryBoundP ((verifyAt (sp := SignPort F G) A h).run st) (fun q => q.isRight = true) 0 := by
  unfold verifyAt
  cases hc : st.cache (h, A.groupsOf h)
  · simp only [StateT.run, hc]
    exact isQueryBoundP_bind (privateCoins_noSign _) (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [StateT.run, hc]
    exact isQueryBoundP_pure _ _ 0

omit [DecidableEq F] in
/-- The ordinary verifier adds no external signing call. -/
theorem verifyAll_noSign {σ : Type} {n : Nat} (keys : Fin n → H) (st : GState F G H σ) :
    IsQueryBoundP ((seqFin fun i => verifyAt (sp := SignPort F G) A (keys i)).run st) (fun q => q.isRight = true) 0 := by
  induction n generalizing st with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ n ih =>
    simp only [seqFin, StateT.run_bind, StateT.run_pure]
    refine isQueryBoundP_bind (m := 0) (verifyAt_noSign A _ st) (fun z _ => ?_)
    exact isQueryBoundP_bind (m := 0) (ih _ z.2) (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- The guarded schema and verifier never add an issuance request. A cached
successful issuance and a failed arity check can only reduce the real number. -/
theorem rawAlgRun_issuerBudget (n0 nh : Nat) (genLbl : List Lbl) (t : Fin (n0 + nh) → G)
    (P : RawAlgProver F G H Lbl enc Input Out) (inp : Input) (gens : List G) (qs : Nat)
    (h : IsQueryBoundP (P.main ⟨inp, fun _ => gens⟩)
      (fun q => isIssueReq (q.value.data.encoded enc) = true) qs) :
    IsQueryBoundP (rawAlgRun enc A (rejectWrongArity L (envS n0 nh genLbl t)) P inp gens)
      (fun q => q.isRight = true) qs := by
  unfold rawAlgRun
  rw [show qs = 0 + (qs + (0 + 0)) by simp]
  refine isQueryBoundP_bind (isQueryBoundP_pure _ _ 0) (fun st _ => ?_)
  refine isQueryBoundP_bind (h.simulateQ_run_StateT_of_step (rawGameHandler_issuerBudget enc A _ _ _ _) _) (fun z _ => ?_)
  exact isQueryBoundP_bind (verifyAll_noSign A _ _) (fun _ _ => isQueryBoundP_pure _ _ 0)

end Agm.Bbs
