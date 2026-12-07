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

/-- Route each ordinary signing-or-coin request to the same response type in the larger interface. -/
def liftToSignHashImpl : QueryImpl (SignPort F G) (OracleComp (SignHashSpec F G))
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

section SplitCompiler

variable [Fintype F]
variable (signer : QueryImpl (signSpec F G) (StateT (ScalarTable F) ProbComp))

private abbrev RawState := GState F G H (env.σ × List (RawIssueAttempt Raw F))
private abbrev LeftState := RawState (H := H) (Raw := Raw) env × (ScalarTable F × ScalarTable F)
private abbrev RightState := ScalarTable F × (RawState (H := H) (Raw := Raw) env × ScalarTable F)

private def flip {D T : Type} : D × (T × T) → T × (D × T) := fun z => (z.2.1, z.1, z.2.2)

private noncomputable def explicitRaw := QueryImpl.nest (publicRawHandler enc A env) (splitWithSigning signer)

private noncomputable def compiledRaw := QueryImpl.nest (compilePublicStep enc)
  (QueryImpl.nest (rawGameHandler enc A env) (signingWithCoins signer))

omit [DecidableEq F] [DecidableEq Lbl] [Fintype F] in
private theorem actualCoinStep (n : Nat) (gs : Groups (Grp G)) (cs : Unit → List (List F))
    (hCoins : ∀ n st, (env.step (.coins n)).run st =
      (fun a => ((a, []), st)) <$> (liftM ($ᵗ (Fin (n + 1))) : OracleComp (SignPort F G) _))
    (st : RawState (H := H) (Raw := Raw) env) (priv : ScalarTable F) :
    ((QueryImpl.nest (rawGameHandler enc A env) (signingWithCoins signer)
      ⟨⟨.coins n, gs⟩, cs⟩).run (st, priv)) = (fun a => (⟨a, fun _ => []⟩, st, priv)) <$> ($ᵗ (Fin (n + 1))) := by
  rw [nest_run]
  have he : (rawGameHandler enc A env ⟨⟨.coins n, gs⟩, cs⟩).run st =
      (fun a => (⟨a, fun _ => []⟩, st)) <$> (liftM ($ᵗ (Fin (n + 1))) : OracleComp (SignPort F G) _) := by
    change ((handler A env ⟨⟨.env (.coins n), gs⟩, cs⟩).run (st.mapEnv Prod.fst) >>= _) = _
    rw [handler_env_run]
    simp only [GState.mapEnv, hCoins, recordRawRequest]
    erw [bind_assoc, bind_map_left]
    simp only [List.append_nil]
    rfl
  rw [he, simulateQ_map, StateT.run_map, Functor.map_map]
  change _ <$> (simulateQ (QueryImpl.ofLift unifSpec (StateT (ScalarTable F) ProbComp) + signer)
    (liftM ($ᵗ (Fin (n + 1))) : OracleComp (SignPort F G) _)).run priv = _
  rw [simulateQ_add_lift_run, Functor.map_map]

omit [DecidableEq Lbl] in
private theorem explicit_compiled_step
    (hCoins : ∀ n st, (env.step (.coins n)).run st =
      (fun a => ((a, []), st)) <$> (liftM ($ᵗ (Fin (n + 1))) : OracleComp (SignPort F G) _))
    (q : (PublicRawSpec F G H Lbl enc).Domain) (st : LeftState (H := H) (Raw := Raw) env) :
    Prod.map id flip <$> (explicitRaw enc A env signer q).run st =ᵈ
      (compiledRaw enc A env signer q).run (flip st) := by
  rcases st with ⟨raw, pub, priv⟩
  rcases q with ⟨⟨r, gs⟩, cs⟩
  unfold explicitRaw compiledRaw
  rw [nest_run, nest_run]
  have hf1 : (flip (raw, pub, priv)).1 = pub := rfl
  have hf2 : (flip (raw, pub, priv)).2 = (raw, priv) := rfl
  rw [hf1, hf2]
  cases r with
  | inl r =>
    let q : (RawSpec F G H Lbl enc).Domain := ⟨⟨r, gs⟩, cs⟩
    have he : (compilePublicStep enc ⟨⟨.inl r, gs⟩, cs⟩).run pub =
        (fun a => (a, pub)) <$> (liftM ((RawSpec F G H Lbl enc).query q) : OracleComp (RawSpec F G H Lbl enc) _) := by
      change (StateT.lift ((RawSpec F G H Lbl enc).query q) :
        StateT (ScalarTable F) (OracleComp (RawSpec F G H Lbl enc)) _).run pub = _
      rw [StateT.run_lift, bind_pure_comp]
    change (Prod.map id flip <$> ((fun z => (z.1.1, z.1.2, z.2)) <$>
        (simulateQ (splitWithSigning signer) (liftToSignHash ((rawGameHandler enc A env q).run raw))).run (pub, priv))) =ᵈ _
    rw [liftToSignHash_split, he, simulateQ_map, simulateQ_spec_query, StateT.run_map, nest_run]
    simp only [Functor.map_map, Prod.map, id, flip]
    rfl
  | inr key =>
    let q : (PublicRawSpec F G H Lbl enc).Domain := ⟨⟨.inr key, gs⟩, cs⟩
    let plain := fun a : F => (⟨a, fun _ => []⟩ : (PublicRawSpec F G H Lbl enc).Range q)
    have ep : (simulateQ (splitWithSigning signer) ((publicRawHandler enc A env q).run raw)).run (pub, priv) =
        (fun z => ((plain z.1, raw), z.2, priv)) <$> (readScalar key).run pub := by
      change ((simulateQ (splitWithSigning signer)
        ((liftM ((SignHashSpec F G).query (.inr (.inl key))) : OracleComp (SignHashSpec F G) _) >>=
          fun a => pure (plain a, raw))).run (pub, priv)) = _
      rw [bind_pure_comp, simulateQ_map, simulateQ_spec_query, StateT.run_map]
      change _ <$> ((readScalar key).run pub >>= fun z => pure (z.1, z.2, priv)) = _
      rw [bind_pure_comp, Functor.map_map]
    change (Prod.map id flip <$> ((fun z => (z.1.1, z.1.2, z.2)) <$>
        (simulateQ (splitWithSigning signer) ((publicRawHandler enc A env q).run raw)).run (pub, priv))) =ᵈ _
    rw [ep]
    cases hb : pub key with
    | some e =>
      have hc : (compilePublicStep enc q).run pub = pure (plain e, pub) := by
        change (match pub key with | some e => _ | none => _) = _
        rw [hb]
      rw [hc, simulateQ_pure, StateT.run_pure]
      have hKeep : Function.update pub key (some e) = pub := by
        funext a
        by_cases h : a = key
        · subst a
          simp [hb]
        · simp [Function.update_of_ne h]
      have hread : (readScalar key).run pub = pure (e, pub) := by
        simp [readScalar, StateT.run, hb, hKeep]
      rw [hread]
      simp [flip, Prod.map]
    | none =>
      let coinKey : (RawSpec F G H Lbl enc).Domain := ⟨⟨.coins (Fintype.card F - 1), gs⟩, cs⟩
      let wrap (ans : (RawSpec F G H Lbl enc).Range coinKey) :
          (PublicRawSpec F G H Lbl enc).Range q × ScalarTable F :=
        (⟨coinScalar ans.data, ans.groups⟩, Function.update pub key (some (coinScalar ans.data)))
      have hc : (compilePublicStep enc q).run pub =
          wrap <$> (liftM ((RawSpec F G H Lbl enc).query coinKey) : OracleComp (RawSpec F G H Lbl enc) _) := by
        change (match pub key with | some e => _ | none => _) = _
        rw [hb, bind_pure_comp]
      rw [hc, simulateQ_map, simulateQ_spec_query, StateT.run_map]
      have hCoin := actualCoinStep enc A env signer (Fintype.card F - 1) gs cs hCoins raw priv
      rw [show ((QueryImpl.nest (rawGameHandler enc A env) (signingWithCoins signer)) coinKey).run (raw, priv) = _ from hCoin]
      have hread : (readScalar key).run pub = (fun a => (a, Function.update pub key (some a))) <$> ($ᵗ F) := by
        simp [readScalar, StateT.run, hb]
      rw [hread]
      simp only [Functor.map_map, Prod.map, id, flip]
      have hs := ((coinScalar_law (F := F)).map (fun a => (plain a, Function.update pub key (some a), raw, priv))).symm
      simpa only [Functor.map_map, Function.comp_def, flip] using hs

omit [DecidableEq Lbl] in
private theorem explicit_compiled_program
    (hCoins : ∀ n st, (env.step (.coins n)).run st =
      (fun a => ((a, []), st)) <$> (liftM ($ᵗ (Fin (n + 1))) : OracleComp (SignPort F G) _))
    (P : OracleComp (PublicRawSpec F G H Lbl enc) α) (st : LeftState (H := H) (Raw := Raw) env) :
    Prod.map id flip <$> (simulateQ (explicitRaw enc A env signer) P).run st =ᵈ
      (simulateQ (compiledRaw enc A env signer) P).run (flip st) := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => exact EvalDistEq.rfl
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    refine (EvalDistEq.bind_right ((explicitRaw enc A env signer q).run st) fun z => ih z.1 z.2).trans ?_
    let cont := fun z : (PublicRawSpec F G H Lbl enc).Range q × RightState (H := H) (Raw := Raw) env =>
      (simulateQ (compiledRaw enc A env signer) (next z.1)).run z.2
    change ((explicitRaw enc A env signer q).run st >>= fun z => cont (Prod.map id flip z)) =ᵈ _
    rw [← bind_map_left]
    exact EvalDistEq.bind (explicit_compiled_step enc A env signer hCoins q st) (fun _ => EvalDistEq.rfl)

omit [DecidableEq Lbl] in
private theorem body_compile
    (hCoins : ∀ n st, (env.step (.coins n)).run st =
      (fun a => ((a, []), st)) <$> (liftM ($ᵗ (Fin (n + 1))) : OracleComp (SignPort F G) _))
    (P : OracleComp (PublicRawSpec F G H Lbl enc) α)
    (raw : RawState (H := H) (Raw := Raw) env) (pub priv : ScalarTable F) :
    (fun z => (z.1, z.2.2)) <$> (simulateQ (splitWithSigning signer)
        ((simulateQ (publicRawHandler enc A env) P).run raw)).run (pub, priv) =ᵈ
      (simulateQ (signingWithCoins signer)
        ((simulateQ (rawGameHandler enc A env) (compilePublic enc P pub)).run raw)).run priv := by
  have left := simulateQ_nest' (publicRawHandler enc A env) (splitWithSigning signer) P raw (pub, priv)
  have he := (explicit_compiled_program enc A env signer hCoins P (raw, pub, priv)).map
    (fun z => ((z.1, z.2.2.1), z.2.2.2))
  unfold explicitRaw compiledRaw at he
  unfold compilePublic
  rw [left]
  simp only [Functor.map_map, Prod.map, id, flip] at he ⊢
  have right := simulateQ_nest' (compilePublicStep enc) (QueryImpl.nest (rawGameHandler enc A env) (signingWithCoins signer))
    P pub (raw, priv)
  have right' := simulateQ_nest' (rawGameHandler enc A env) (signingWithCoins signer)
    ((fun x => x.1) <$> (simulateQ (compilePublicStep enc) P).run pub) raw priv
  rw [right']
  rw [simulateQ_map, StateT.run_map, Functor.map_map]
  have rightMap := congrArg (fun p => (fun r => ((r.1.1, r.2.1), r.2.2)) <$> p) right
  simp only [Functor.map_map] at rightMap
  rw [rightMap]
  exact he

omit [DecidableEq Lbl] in
/-- The explicit independent public signing-hash experiment and the ordinary
algebraic prover with the public scalar compiler give the same complete raw
chronology and private signer cache. The correspondence includes verification. -/
theorem publicRawAlgRun_split
    (hCoins : ∀ n st, (env.step (.coins n)).run st =
      (fun a => ((a, []), st)) <$> (liftM ($ᵗ (Fin (n + 1))) : OracleComp (SignPort F G) _))
    (P : PublicRawProver F G H Lbl enc Input Out) (inp : Input) (gs : List G) (priv : ScalarTable F) :
    (fun z => (z.1, z.2.2)) <$> (simulateQ (splitWithSigning signer)
        (publicRawAlgRun enc A env P inp gs)).run (fun _ => none, priv) =ᵈ
      (simulateQ (signingWithCoins signer) (rawAlgRun enc A env (simulatePublicProver enc P) inp gs)).run priv := by
  unfold publicRawAlgRun rawAlgRun simulatePublicProver
  simp only [simulateQ_bind, StateT.run_bind, map_bind, liftToSignHash_split, bind_map_left]
  apply EvalDistEq.bind_right
  intro z
  let source := P.main ⟨inp, fun _ => gs⟩
  let raw : RawState (H := H) (Raw := Raw) env := ⟨gs, fun _ => none, z.1, []⟩
  let finish (v : Explained F Out (Grp G) × RawState (H := H) (Raw := Raw) env) :
      OracleComp (SignPort F G) (AlgResult A × env.σ × List (RawIssueAttempt Raw F)) := do
    let o := v.1.value.data
    let (ω, s) ← (seqFin fun i => verifyAt (sp := SignPort F G) A (A.S.hashOf i o)).run v.2
    pure (⟨A.S.accepts o ω, o, s.basis, fun i => extractAt A s o i⟩, s.envState)
  let close := fun w : (Explained F Out (Grp G) × RawState (H := H) (Raw := Raw) env) × ScalarTable F =>
    (simulateQ (signingWithCoins signer) (finish w.1)).run w.2
  have closeLaw (w : (Explained F Out (Grp G) × RawState (H := H) (Raw := Raw) env) × (ScalarTable F × ScalarTable F)) :
      (fun a => (a.1, a.2.2)) <$> (simulateQ (splitWithSigning signer) (liftToSignHash (finish w.1))).run w.2 =
        close (w.1, w.2.2) := by
    rw [liftToSignHash_split, Functor.map_map]
    change id <$> (simulateQ (signingWithCoins signer) (finish w.1)).run w.2.2 = _
    rw [id_map]
  have hBody := body_compile enc A env signer hCoins source raw (fun _ => none) z.2
  have hFinish := EvalDistEq.bind (f := close) (g := close) hBody (fun _ => EvalDistEq.rfl)
  rw [bind_map_left] at hFinish
  calc
    _ =ᵈ ((simulateQ (splitWithSigning signer) ((simulateQ (publicRawHandler enc A env) source).run raw)).run
        (fun _ => none, z.2) >>= fun w => close (w.1, w.2.2)) := by
      apply EvalDistEq.bind_right
      intro w
      have he := closeLaw w
      simp only [finish, liftToSignHash, simulateQ_bind, StateT.run_bind, map_bind] at he
      simpa only [liftToSignHash] using (he ▸ (EvalDistEq.rfl : close (w.1, w.2.2) =ᵈ close (w.1, w.2.2)))
    _ =ᵈ _ := by
      simpa only [close, finish, simulateQ_bind, StateT.run_bind] using hFinish

end SplitCompiler

end Agm.Bbs
