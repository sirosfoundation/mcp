-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.ExternalIssuanceHistory
import Agm.Proofs.SigningPublicHash
import Agm.Proofs.RawPresentationUnforge

/-! # The external, secret-prefixed signing hash in the presentation experiment

An algebraic prover issues typed credential vectors throughout its run.
The external signer uses its single typed scalar table at the signing
fields and the verifier keeps all real issuance replies.
-/

namespace Agm.Bbs
open OracleComp OracleSpec ENNReal

variable {F G Out : Type} [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F]
variable (ip : IssuerParams F) (gv : Nat → G) (x : F)
abbrev signingWithCoins (sign : QueryImpl (signSpec F G) (StateT (ScalarTable F) ProbComp)) :=
  QueryImpl.ofLift unifSpec (StateT (ScalarTable F) ProbComp) + sign

theorem keyedCoinsClient_slice (p : OracleComp (unifSpec + signSpec F G) Out) (table : ScalarTable F) :
    Prod.map id (signingSlice x ip.domain) <$> (simulateQ (signingWithCoins (keyedSignImpl ip gv x)) p).run table =
      (simulateQ (signingWithCoins (signImpl ip gv x)) p).run (signingSlice x ip.domain table) := by
  induction p using OracleComp.inductionOn generalizing table with
  | pure _ => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases q with n | m
    · change ((fun a => (a,table)) <$> (liftM (unifSpec.query n) : ProbComp _)) >>= _ = _
      change _ = ((fun a => (a,signingSlice x ip.domain table)) <$> (liftM (unifSpec.query n) : ProbComp _)) >>= _
      erw [bind_map_left, bind_map_left]
      exact bind_congr (fun a => ih a table)
    · change _ = (signImpl ip gv x m).run (signingSlice x ip.domain table) >>= _
      rw [← keyedSignImpl_slice]
      erw [bind_map_left]
      exact bind_congr (fun z => ih z.1 z.2)

variable {Lbl H Inp : Type} {L m : Nat} {Raw : Fin L → Type}
variable {Stmt Proof Commit : Fin m → Type}
variable [DecidableEq H] [DecidableEq G] [DecidableEq Lbl]
variable (n0 nh : Nat) (genLbl : List Lbl) (g : G) (t : Fin (n0 + nh) → G)
variable (enc : (j : Fin L) → Raw j → F)
variable (A : AlgStarSetting F G m Stmt Proof Commit H Out)
variable (P : RawAlgProver F G H Lbl enc Inp Out) (inp : Inp) (gens : List G)

local notation "leftEnv" => rejectWrongArity L (envH ip x n0 nh genLbl g t)
local notation "rightEnv" => rejectWrongArity L (envS (F := F) n0 nh genLbl t)
local notation "baseGen" => genVal g fun i : Fin n0 => t (Fin.castAdd nh i)
local notation "external" => signingWithCoins (keyedSignImpl ip baseGen x)
local notation "cached" => signingWithCoins (signImpl ip baseGen x)

/-- Compare the two real typed histories after projecting their signed fields.
The algebraic extraction result is kept jointly with the full sequence. -/
theorem rawKeyedPresentation_couple (hwf : ip.WF n0) :
    (fun z => (z.1,encodeAttempts enc z.2.2)) <$> rawAlgRun enc A leftEnv P inp gens =ᵈ
      (fun z => (z.1.1,encodeAttempts enc z.1.2.2)) <$>
        (simulateQ external (rawAlgRun enc A rightEnv P inp gens)).run (fun _ => none) := by
  let project := fun z : (AlgResult A × ((rightEnv).σ × List (IssueAttempt F))) × ScalarTable F => (z.1.1,z.1.2.2)
  have coupled := (loggedExternalSigningRun ip x n0 nh genLbl g t L hwf A (encodeAlgProver enc P) inp gens).map project
  rw [← rawAlgRun_encode enc A leftEnv P inp gens, ← rawAlgRun_encode enc A rightEnv P inp gens,
    simulateQ_map, StateT.run_map] at coupled
  simp only [Functor.map_map, project, Prod.map, id] at coupled
  have slice := congrArg (fun run => (fun z => (z.1.1,encodeAttempts enc z.1.2.2)) <$> run)
    (keyedCoinsClient_slice ip baseGen x (rawAlgRun enc A rightEnv P inp gens) (fun _ => none))
  simp only [Functor.map_map, Prod.map, id] at slice
  apply coupled.trans
  rw [slice]
  rfl

end Agm.Bbs
