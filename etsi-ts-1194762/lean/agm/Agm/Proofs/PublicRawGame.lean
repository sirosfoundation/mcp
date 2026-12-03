-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.PublicRawClient
import Agm.Proofs.RawIssuerBudget
import Agm.Proofs.GuardedPublicSigning

/-! # The complete typed presentation with an actual public signing hash -/
namespace Agm.Bbs

open OracleComp OracleSpec Star GroupModel.Interaction

set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

variable {F G H Lbl Out Input α : Type} {L m : Nat} {Raw : Fin L → Type}
variable {Stmt Proof Commit : Fin m → Type}
variable [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable [DecidableEq H] [DecidableEq G] [DecidableEq F] [DecidableEq Lbl]
variable (enc : (j : Fin L) → Raw j → F)
variable (A : AlgStarSetting F G m Stmt Proof Commit H Out)
variable (env : Env (SignPort F G) G (EReq F Lbl) ERep)

private def liftToSignHashImpl : QueryImpl (SignPort F G) (OracleComp (SignHashSpec F G))
  | .inl n => (SignHashSpec F G).query (.inl n)
  | .inr ms => (SignHashSpec F G).query (.inr (.inr ms))

/-- Place ordinary typed issuance and verifier coins on the two existing
ports of the larger signing-hash experiment. -/
def liftToSignHash (p : OracleComp (SignPort F G) α) : OracleComp (SignHashSpec F G) α :=
  simulateQ liftToSignHashImpl p

/-- The extra raw query goes to the genuinely public signing hash. It adds no
basis point, presentation challenge cell or issued credential. -/
noncomputable def publicRawHandler : QueryImpl (PublicRawSpec F G H Lbl enc)
    (StateT (GState F G H (env.σ × List (RawIssueAttempt Raw F))) (OracleComp (SignHashSpec F G)))
  | ⟨⟨.inl r, gs⟩, cs⟩ => fun st => liftToSignHash ((rawGameHandler enc A env ⟨⟨r, gs⟩, cs⟩).run st)
  | ⟨⟨.inr key, _⟩, _⟩ => fun st => do
      let a ← (SignHashSpec F G).query (.inr (.inl key))
      pure (⟨a, fun _ => []⟩, st)

/-- Run the typed prover and ordinary verifier with public and signing access
open for the exact CoreSign experiment. -/
noncomputable def publicRawAlgRun (P : PublicRawProver F G H Lbl enc Input Out) (inp : Input)
    (gens : List G) : OracleComp (SignHashSpec F G) (AlgResult A × env.σ × List (RawIssueAttempt Raw F)) := do
  let state ← liftToSignHash env.init
  let (out, st) ← (simulateQ (publicRawHandler enc A env) (P.main ⟨inp, fun _ => gens⟩)).run
    ⟨gens, fun _ => none, state, []⟩
  let o := out.value.data
  let (ω, st) ← liftToSignHash ((seqFin fun i => verifyAt (sp := SignPort F G) A (A.S.hashOf i o)).run st)
  pure (⟨A.S.accepts o ω, o, st.basis, fun i => extractAt A st o i⟩, st.envState)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] in
/-- After separation, ordinary coins and signing cannot touch the public
hash table. This law remains valid for each supplied private signer. -/
theorem liftToSignHash_split
    (signer : QueryImpl (signSpec F G) (StateT (ScalarTable F) ProbComp))
    (p : OracleComp (SignPort F G) α) (pub priv : ScalarTable F) :
    (simulateQ (splitWithSigning signer) (liftToSignHash p)).run (pub, priv) =
      (fun z => (z.1, pub, z.2)) <$> (simulateQ (signingWithCoins signer) p).run priv := by
  induction p using OracleComp.inductionOn generalizing pub priv with
  | pure _ => rfl
  | query_bind q next ih =>
    simp only [liftToSignHash, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at ih ⊢
    have he : (simulateQ (splitWithSigning signer) (liftToSignHashImpl q)).run (pub, priv) =
        (fun z => (z.1, pub, z.2)) <$> (signingWithCoins signer q).run priv := by
      cases q with
      | inl n => simp [liftToSignHashImpl, splitWithSigning, signingWithCoins, StateT.run_lift, QueryImpl.ofLift_apply]
      | inr msgs =>
        simp only [liftToSignHashImpl, simulateQ_spec_query, splitWithSigning, signingWithCoins, QueryImpl.add_apply_inr]
        change ((signer msgs).run priv >>= fun z => pure (z.1, pub, z.2)) =
          ((fun z => (z.1, pub, z.2)) <$> (signer msgs).run priv)
        exact bind_pure_comp _ _
    rw [he, bind_map_left]
    exact bind_congr fun z => ih z.1 pub z.2

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] [DecidableEq G] [DecidableEq F] in
/-- Mapping an ordinary budget onto the larger interface counts precisely its
old signing requests. -/
theorem liftToSignHash_budget (P : OracleComp (SignPort F G) α) (qs : Nat)
    (h : IsQueryBoundP P (fun t => t.isRight = true) qs) :
    IsQueryBoundP (liftToSignHash P) (fun t => t matches .inr (.inr _)) qs := by
  refine IsQueryBoundP.simulateQ_of_step h (fun t ht => ?_) (fun t ht => ?_)
  · cases t with
    | inl n => cases ht
    | inr m => exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · cases t with
    | inl n => exact (isQueryBoundP_query_iff _ _ 0).2 (by simp)
    | inr m => exact (ht rfl).elim

omit [DecidableEq Lbl] in
/-- The extra raw signing-hash port cannot add an issuance request. -/
theorem publicRawAlgRun_issuerBudget {n0 nh : Nat} [DecidableEq Lbl] (genLbl : List Lbl) (t : Fin (n0 + nh) → G)
    (P : PublicRawProver F G H Lbl enc Input Out) (inp : Input) (gens : List G) (qs : Nat)
    (h : IsQueryBoundP (P.main ⟨inp, fun _ => gens⟩)
      (fun q => q.value.data.elim (fun r => isIssueReq (r.encoded enc)) (fun _ => false)) qs) :
    let env := rejectWrongArity L (envS (F := F) n0 nh genLbl t)
    IsQueryBoundP (publicRawAlgRun enc A env P inp gens) (fun q => q matches .inr (.inr _)) qs := by
  intro E
  unfold publicRawAlgRun
  rw [show qs = 0 + (qs + (0 + 0)) by simp]
  refine isQueryBoundP_bind (isQueryBoundP_pure _ _ 0) (fun init _ => ?_)
  refine isQueryBoundP_bind (h.simulateQ_run_StateT_of_step (fun u state => ?_) _) (fun z _ => ?_)
  · rcases u with ⟨⟨r, gs⟩, cs⟩
    cases r with
    | inl r => exact liftToSignHash_budget _ _ (rawGameHandler_issuerBudget enc A _ _ _ _ ⟨⟨r, gs⟩, cs⟩ state)
    | inr key =>
      exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
        (fun _ _ => isQueryBoundP_pure _ _ 0)
  · exact isQueryBoundP_bind (m := 0) (liftToSignHash_budget _ _ (verifyAll_noSign A _ _))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

end Agm.Bbs
