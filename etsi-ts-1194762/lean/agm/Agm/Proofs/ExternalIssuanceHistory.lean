-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.PresentationSigningCoupling

/-! # The external signer retains the same presentation and successful issuance log

Arity checks and chronological issuance-history recording commute with
the one-step coupling between the honest algebraic environment and its
external BBS signer. The verifier result, complete history and signer's
cache are retained in a single distribution.
-/

namespace Agm.Bbs
open OracleComp OracleSpec GroupModel.Interaction

variable {F G Lbl : Type} [Field F] [AddCommGroup G] [Module F G]
variable [DecidableEq F] [DecidableEq Lbl] [SampleableType F]
variable (ip : IssuerParams F) (x : F) (n0 nh : Nat) (genLbl : List Lbl)
variable (g : G) (t : Fin (n0 + nh) → G) (L : Nat)

local notation "leftEnv" => rejectWrongArity L (envH ip x n0 nh genLbl g t)
local notation "rightEnv" => rejectWrongArity L (envS (F := F) n0 nh genLbl t)
local notation "signer" => signImpl ip (genVal g fun i : Fin n0 => t (Fin.castAdd nh i)) x
local notation "external" => QueryImpl.ofLift unifSpec (StateT (List F → Option F) ProbComp) + signer
local notation "leftLog" => withIssuanceHistory leftEnv
local notation "rightLog" => withIssuanceHistory rightEnv

private theorem fixedWidthStep (hwf : ip.WF n0) (r : EReq F Lbl) (st : (leftEnv).σ) :
    (fun p : (ERep r × List G) × (leftEnv).σ => (p.1, toRState x p.2.1, p.2.1.eCache)) <$>
      ((leftEnv).step r).run st =
    (fun p : ((ERep r × List G) × (rightEnv).σ) × (List F → Option F) => (p.1.1,p.1.2,p.2)) <$>
      (simulateQ external (((rightEnv).step r).run (toRState x st.1))).run st.1.eCache := by
  cases r with
  | issue ms =>
    by_cases h : ms.length = L
    · simpa only [rejectWrongArity, h, ite_true, StateT.run] using env_couple ip x n0 nh genLbl g t hwf (.issue ms) st
    · simp [rejectWrongArity, h, StateT.run]
      rfl
  | h2c lbl => exact env_couple ip x n0 nh genLbl g t hwf (.h2c lbl) st
  | coins n => exact env_couple ip x n0 nh genLbl g t hwf (.coins n) st

private theorem loggedStep (hwf : ip.WF n0) (r : EReq F Lbl) (st : (leftLog).σ) :
    (fun p : (ERep r × List G) × (leftLog).σ =>
       (p.1,(toRState x p.2.1.1,p.2.2),p.2.1.1.eCache)) <$> ((leftLog).step r).run st =
    (fun p : ((ERep r × List G) × (rightLog).σ) × (List F → Option F) => (p.1.1,p.1.2,p.2)) <$>
      (simulateQ external (((rightLog).step r).run (toRState x st.1.1,st.2))).run st.1.1.eCache := by
  let remember (p : (ERep r × List G) × (rightEnv).σ × (List F → Option F)) :=
    (p.1,(p.2.1,recordIssue st.2 r p.1.1),p.2.2)
  have coupled := congrArg (fun trial => remember <$> trial) (fixedWidthStep ip x n0 nh genLbl g t L hwf r st.1)
  have right : ((rightLog).step r).run (toRState x st.1.1,st.2) =
      (fun a => (a.1,a.2,recordIssue st.2 r a.1.1)) <$> ((rightEnv).step r).run (toRState x st.1.1) := by
    simp only [withIssuanceHistory, StateT.run, bind_pure_comp]
  have left : ((leftLog).step r).run st =
      (fun a => (a.1,a.2,recordIssue st.2 r a.1.1)) <$> ((leftEnv).step r).run st.1 := by
    simp only [withIssuanceHistory, StateT.run, bind_pure_comp]
  rw [right, left, simulateQ_map, StateT.run_map]
  simpa only [Functor.map_map, Function.comp_def, Prod.map, id, remember] using coupled

variable {m : Nat} {Stmt Proof Commit : Fin m → Type} {H Out Inp : Type}
variable [DecidableEq G] [DecidableEq H]

/-- Jointly retaining the entire history and cache prevents a successful
repeated request or a refused request from changing the apparent winner. -/
theorem loggedExternalSigningRun (hwf : ip.WF n0) (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (P : AlgProver F G H (EReq F Lbl) ERep Inp Out) (inp : Inp) (gens : List G) :
    (fun z => ((z.1,(toRState x z.2.1.1,z.2.2)),z.2.1.1.eCache)) <$>
      algRunSt A leftLog P inp gens =ᵈ
      (simulateQ external (algRunSt A rightLog P inp gens)).run (fun _ => none) := by
  let fR := fun s : (leftLog).σ => (toRState x s.1.1,s.2)
  let fC := fun s : (leftLog).σ => s.1.1.eCache
  let init : (leftLog).σ := ((⟨fun _ => none, genPos genLbl n0, n0, 0, []⟩,
    (((g,gRow) :: (List.range n0).map fun k => (tAt t k,unitRow k)).map Prod.snd)),[])
  refine algRunSt_couple_joint signer A leftLog rightLog init (fR init) (by simp [withIssuanceHistory, rejectWrongArity, envH, init])
    (by simp [withIssuanceHistory, rejectWrongArity, envS, fR, init, toRState]) fR fC rfl (fun q st => ?_) P inp gens
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | hash hh => rw [hash_step signer A leftLog rightLog fR fC hh groups coeffs st]
  | env r => rw [env_step signer A leftLog rightLog fR fC r groups coeffs st
      (loggedStep ip x n0 nh genLbl g t L hwf r st.envState)]

end Agm.Bbs
