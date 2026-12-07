-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.PublicRawGame
import Agm.Proofs.GuardedRawGame

/-! # Always-refused typed requests still reach the actual CoreSign handler -/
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
variable (n0 nh : Nat) (genLbl : List Lbl) (points : Fin (n0 + nh) → G)
variable (allow : List F → Bool)

/-- A public test says whether a vector can receive a signature. A denied
vector is still sent to real CoreSign. It cannot consume a success in the
successful-issuance memo; the service's refusal is handled normally. -/
abbrev forwardDeniedEnv (env : Env (SignPort F G) G (EReq F Lbl) ERep) : Env (SignPort F G) G (EReq F Lbl) ERep where
  σ := env.σ
  init := env.init
  step
    | .issue msgs => fun st => if allow msgs then (env.step (.issue msgs)).run st else do
        let _ ← (SignPort F G).query (.inr msgs)
        pure ((none, []), st)
    | .coins n => env.step (.coins n)
    | .h2c l => env.step (.h2c l)

private def staticSignPort (allow : List F → Bool) : QueryImpl (SignPort F G) (OracleComp (SignPort F G))
  | .inl n => (SignPort F G).query (.inl n)
  | .inr ms => if allow ms then (SignPort F G).query (.inr ms) else pure none

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] [DecidableEq G] [DecidableEq F] in
private theorem lift_filter (p : OracleComp (SignPort F G) α) :
    simulateQ (staticSignFilter allow) (liftToSignHash p) = liftToSignHash (simulateQ (staticSignPort allow) p) := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q next ih =>
    unfold liftToSignHash at ih ⊢
    simp only [simulateQ_bind, simulateQ_spec_query]
    cases q with
    | inl n => exact bind_congr ih
    | inr msgs =>
      cases h : allow msgs <;> simp only [staticSignPort, staticSignFilter, liftToSignHashImpl, h, ↓reduceIte, Bool.false_eq_true,
        simulateQ_spec_query, simulateQ_pure, pure_bind]
      · exact ih none
      · exact bind_congr ih

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] [DecidableEq G] [DecidableEq F] in
private theorem filter_coins (pc : ProbComp α) :
    simulateQ (staticSignPort (G := G) allow) (liftM pc : OracleComp (SignPort F G) α) = liftM pc := by
  induction pc using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n next ih =>
    change simulateQ (staticSignPort (G := G) allow)
      ((liftM ((SignPort F G).query (.inl n)) : OracleComp (SignPort F G) _) >>= fun a => liftM (next a)) = _
    simp only [simulateQ_bind, simulateQ_spec_query, staticSignPort]
    exact bind_congr ih

private noncomputable abbrev env := rejectWrongArity L (envS (F := F) n0 nh genLbl points)

omit [Field F] [Module F G] [SampleableType F] [DecidableEq G] in
private theorem env_filter_step (r : EReq F Lbl) (st : RState F Lbl) :
    simulateQ (staticSignPort allow) (((forwardDeniedEnv allow (env (L := L) n0 nh genLbl points)).step r).run st) =
      ((guardIssuerEnv allow (env (L := L) n0 nh genLbl points)).step r).run st := by
  cases r with
  | h2c label =>
    cases h : st.h2c label <;> simp [env, rejectWrongArity, forwardDeniedEnv, envS, sStep, StateT.run, h]
  | coins n =>
    change simulateQ (staticSignPort allow)
      ((liftM ($ᵗ (Fin (n + 1))) : OracleComp (SignPort F G) _) >>= fun a => pure ((a, []), st)) = _
    simp only [simulateQ_bind, filter_coins, simulateQ_pure]
    rfl
  | issue msgs =>
    cases hw : allow msgs with
    | false => simp [forwardDeniedEnv, StateT.run, hw, staticSignPort]
    | true =>
      by_cases hl : msgs.length = L
      · cases hc : st.eCache msgs with
        | some e => simp [forwardDeniedEnv, env, rejectWrongArity, envS, sStep, StateT.run, hw, hl, hc]
        | none =>
          simp only [forwardDeniedEnv, env, rejectWrongArity, envS, sStep, StateT.run, hw, ite_true, hl, hc,
            simulateQ_bind, simulateQ_spec_query, staticSignPort]
          apply bind_congr
          rintro (_ | ⟨_, _⟩) <;> rfl
      · simp [forwardDeniedEnv, env, rejectWrongArity, StateT.run, hw, hl]

private abbrev RawState := GState F G H (RState F Lbl × List (RawIssueAttempt Raw F))

private theorem port_raw_step (q : (RawSpec F G H Lbl enc).Domain) (st : RawState (F := F) (G := G) (H := H) (Raw := Raw) (Lbl := Lbl)) :
    simulateQ (staticSignPort allow)
      ((rawGameHandler enc A (forwardDeniedEnv allow (env (L := L) n0 nh genLbl points)) q).run st) =
      (rawGameHandler enc A (guardIssuerEnv allow (env (L := L) n0 nh genLbl points)) q).run st := by
  rcases q with ⟨⟨r, gs⟩, cs⟩
  cases r with
  | hash key =>
    cases h : st.cache (key, gs ()) <;> simp [rawGameHandler, encodeExplained, RawRequest.encoded, handler,
      StateT.run, GState.mapEnv, h, filter_coins]
  | issue v =>
    simp only [rawGameHandler, encodeExplained, RawRequest.encoded, handler, StateT.run, GState.mapEnv,
      bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure]
    erw [env_filter_step (L := L) n0 nh genLbl points allow (.issue (encodeVector enc v)) st.envState.1]
    rfl
  | h2c label =>
    simp only [rawGameHandler, encodeExplained, RawRequest.encoded, handler, StateT.run, GState.mapEnv,
      bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure]
    erw [env_filter_step (L := L) n0 nh genLbl points allow (.h2c label) st.envState.1]
    rfl
  | coins n =>
    simp only [rawGameHandler, encodeExplained, RawRequest.encoded, handler, StateT.run, GState.mapEnv,
      bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure]
    erw [env_filter_step (L := L) n0 nh genLbl points allow (.coins n) st.envState.1]
    rfl

private theorem port_public_step (q : (PublicRawSpec F G H Lbl enc).Domain)
    (st : RawState (F := F) (G := G) (H := H) (Raw := Raw) (Lbl := Lbl)) :
    simulateQ (staticSignFilter allow)
      ((publicRawHandler enc A (forwardDeniedEnv allow (env (L := L) n0 nh genLbl points)) q).run st) =
      (publicRawHandler enc A (guardIssuerEnv allow (env (L := L) n0 nh genLbl points)) q).run st := by
  rcases q with ⟨⟨r, gs⟩, cs⟩
  cases r with
  | inl r =>
    change simulateQ (staticSignFilter allow) (liftToSignHash
      ((rawGameHandler enc A (forwardDeniedEnv allow (env (L := L) n0 nh genLbl points)) ⟨⟨r, gs⟩, cs⟩).run st)) = _
    rw [lift_filter, port_raw_step]
    rfl
  | inr key =>
    change simulateQ (staticSignFilter allow)
      ((liftM ((SignHashSpec F G).query (.inr (.inl key))) : OracleComp (SignHashSpec F G) _) >>= _) = _
    simp only [simulateQ_bind, simulateQ_spec_query, staticSignFilter, simulateQ_pure]
    rfl

private theorem port_public_program (P : OracleComp (PublicRawSpec F G H Lbl enc) α)
    (st : RawState (F := F) (G := G) (H := H) (Raw := Raw) (Lbl := Lbl)) :
    simulateQ (staticSignFilter allow)
      ((simulateQ (publicRawHandler enc A (forwardDeniedEnv allow (env (L := L) n0 nh genLbl points))) P).run st) =
      (simulateQ (publicRawHandler enc A (guardIssuerEnv allow (env (L := L) n0 nh genLbl points))) P).run st := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => rfl
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    erw [port_public_step enc A n0 nh genLbl points allow q st]
    exact bind_congr (fun (z : (PublicRawSpec F G H Lbl enc).Range q × RawState) => ih z.1 z.2)

omit [DecidableEq F] in
private theorem verifier_static {σ : Type} {n : Nat} (keys : Fin n → H) (st : GState F G H σ) :
    simulateQ (staticSignPort (G := G) allow) ((seqFin fun i => verifyAt (sp := SignPort F G) A (keys i)).run st) =
      (seqFin fun i => verifyAt (sp := SignPort F G) A (keys i)).run st := by
  have atKey (y : H) (s : GState F G H σ) : simulateQ (staticSignPort (G := G) allow) ((verifyAt (sp := SignPort F G) A y).run s) =
      (verifyAt (sp := SignPort F G) A y).run s := by
    change simulateQ (staticSignPort allow) (match s.cache (y, A.groupsOf y) with | some e => _ | none => _) = _
    cases h : s.cache (y, A.groupsOf y)
    · simp [verifyAt, StateT.run, h, filter_coins]
    · simp [verifyAt, StateT.run, h]
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    simp only [seqFin, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, atKey, ih]

/-- Replacing the backend with the deterministic public signing filter moves
the test to the typed issuance port. The returned history still contains
rejected attempts. No assumptions on the occurrence of denied inputs or on
any cache are used. -/
theorem forwardDenied_publicRawAlgRun (P : PublicRawProver F G H Lbl enc Input Out) (inp : Input) (gs : List G) :
    simulateQ (staticSignFilter allow)
      (publicRawAlgRun enc A (forwardDeniedEnv allow (env (L := L) n0 nh genLbl points)) P inp gs) =
      publicRawAlgRun enc A (guardIssuerEnv allow (env (L := L) n0 nh genLbl points)) P inp gs := by
  unfold publicRawAlgRun
  simp only [simulateQ_bind, lift_filter, verifier_static, simulateQ_pure]
  apply bind_congr
  intro init
  erw [port_public_program enc A n0 nh genLbl points allow (P.main ⟨inp, fun _ => gs⟩) ⟨gs, fun _ => none, init, []⟩]

private theorem deniedStepBudget (q : (RawSpec F G H Lbl enc).Domain) (st : RawState (F := F) (G := G) (H := H) (Raw := Raw) (Lbl := Lbl)) :
    IsQueryBoundP ((rawGameHandler enc A (forwardDeniedEnv allow (env (L := L) n0 nh genLbl points)) q).run st)
      (fun q => q.isRight = true) (if isIssueReq (q.value.data.encoded enc) = true then 1 else 0) := by
  rcases q with ⟨⟨r, gs⟩, cs⟩
  cases r with
  | hash key => exact rawGameHandler_issuerBudget enc A n0 nh genLbl points ⟨⟨.hash key, gs⟩, cs⟩ st
  | h2c label => exact rawGameHandler_issuerBudget enc A n0 nh genLbl points ⟨⟨.h2c label, gs⟩, cs⟩ st
  | coins n => exact rawGameHandler_issuerBudget enc A n0 nh genLbl points ⟨⟨.coins n, gs⟩, cs⟩ st
  | issue v =>
    let msgs := encodeVector enc v
    cases hw : allow msgs with
    | false =>
      have hn : allow (encodeVector enc v) = false := hw
      simp only [rawGameHandler, encodeExplained, RawRequest.encoded, handler, StateT.run, GState.mapEnv,
        forwardDeniedEnv, hn, Bool.false_eq_true, ite_false, bind_assoc, pure_bind, isIssueReq, ite_true]
      exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
        (fun _ _ => isQueryBoundP_pure _ _ 0)
    | true =>
      have hn : allow (encodeVector enc v) = true := hw
      have he : (rawGameHandler enc A (forwardDeniedEnv allow (env (L := L) n0 nh genLbl points))
          ⟨⟨.issue v, gs⟩, cs⟩).run st = (rawGameHandler enc A (env (L := L) n0 nh genLbl points)
            ⟨⟨.issue v, gs⟩, cs⟩).run st := by
        simp [rawGameHandler, encodeExplained, RawRequest.encoded, handler, StateT.run, GState.mapEnv, forwardDeniedEnv, hn]
      rw [he]
      exact rawGameHandler_issuerBudget enc A n0 nh genLbl points ⟨⟨.issue v, gs⟩, cs⟩ st

/-- Even a denied request that still calls real CoreSign spends at most its
original issuance slot. The public hash and verifier add no signing calls. -/
theorem forwardDenied_issuerBudget (P : PublicRawProver F G H Lbl enc Input Out) (inp : Input) (gs : List G) (qs : Nat)
    (h : IsQueryBoundP (P.main ⟨inp, fun _ => gs⟩)
      (fun q => q.value.data.elim (fun r => isIssueReq (r.encoded enc)) (fun _ => false)) qs) :
    IsQueryBoundP (publicRawAlgRun enc A (forwardDeniedEnv allow (env (L := L) n0 nh genLbl points)) P inp gs)
      (fun q => q matches .inr (.inr _)) qs := by
  unfold publicRawAlgRun
  rw [show qs = 0 + (qs + (0 + 0)) by simp]
  refine isQueryBoundP_bind (isQueryBoundP_pure _ _ 0) (fun init _ => ?_)
  refine isQueryBoundP_bind (h.simulateQ_run_StateT_of_step (fun u state => ?_) _) (fun z _ => ?_)
  · rcases u with ⟨⟨r, groups⟩, cs⟩
    cases r with
    | inl r => exact liftToSignHash_budget _ _ (deniedStepBudget enc A n0 nh genLbl points allow ⟨⟨r, groups⟩, cs⟩ state)
    | inr key =>
      exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
        (fun _ _ => isQueryBoundP_pure _ _ 0)
  · exact isQueryBoundP_bind (m := 0) (liftToSignHash_budget _ _ (verifyAll_noSign A _ _))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

end Agm.Bbs
