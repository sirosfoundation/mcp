-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.ProfileCorePresentation
import Agm.Proofs.PublicCorePresentation

/-! # Exact raw ingress correspondence for the actual shared CoreSign handler -/
namespace Agm.Bbs

open OracleComp OracleSpec Star GroupModel.Interaction

set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

variable {F G H Lbl Out Input α : Type} {m : Nat}
variable {Stmt Proof Commit : Fin m → Type}
variable [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable [DecidableEq H] [DecidableEq G] [DecidableEq F] [DecidableEq Lbl]
variable (ip : IssuerParams F) (gv : Nat → G) (x : F) (L : Nat)

/-- An ineligible input always returns a refusal. A well-formed input with an
identity numerator still reads and updates its actual shared hash cell. -/
theorem coreSignTyped_run_denied (msgs : List F) (tab : ScalarTable F) (denied : signEligible ip gv x L msgs = false) :
    (coreSignTyped ip gv x L msgs).run tab =
      if x = 0 ∨ msgs.length ≠ L then pure (none, tab)
      else (fun z => (none, z.2)) <$> (readScalar (signingFields x ip.domain msgs)).run tab := by
  by_cases hd : x = 0 ∨ msgs.length ≠ L
  · simp [coreSignTyped, StateT.run, hd]
  · have hx : x ≠ 0 := fun h => hd (Or.inl h)
    have hl : msgs.length = L := not_ne_iff.mp (fun h => hd (Or.inr h))
    have hB : issuerB ip gv msgs = 0 := by
      by_contra hn
      simp [signEligible, hx, hl, hn] at denied
    simp only [coreSignTyped, StateT.run, hd, ite_false, hB, or_true, ite_true, bind_pure_comp]

variable (n0 nh : Nat) (genLbl : List Lbl) (points : Fin (n0 + nh) → G)

private noncomputable abbrev ingress := rejectWrongArity L (envS (F := F) n0 nh genLbl points)

private abbrev allowed := signEligible ip gv x L

private def eligibleReplies (st : RState F Lbl) : Prop := ∀ msgs, allowed ip gv x L msgs = false → st.eCache msgs = none

private noncomputable abbrev runCore (p : OracleComp (SignPort F G) α) (tab : ScalarTable F) :=
  (simulateQ (checkedShared ip gv x L) (liftToSignHash p)).run tab

private theorem core_bind {β : Type} (p : OracleComp (SignPort F G) α) (k : α → OracleComp (SignPort F G) β) (tab : ScalarTable F) :
    runCore ip gv x L (p >>= k) tab = (runCore ip gv x L p tab >>= fun z => runCore ip gv x L (k z.1) z.2) := by
  simp only [runCore, liftToSignHash, simulateQ_bind, StateT.run_bind]

private theorem core_map {β : Type} (p : OracleComp (SignPort F G) α) (f : α → β) (tab : ScalarTable F) :
    runCore ip gv x L (f <$> p) tab = (fun z => (f z.1, z.2)) <$> runCore ip gv x L p tab := by
  simp only [runCore, liftToSignHash, simulateQ_map, StateT.run_map]

private theorem core_coins (p : ProbComp α) (tab : ScalarTable F) :
    runCore ip gv x L (liftM p) tab = (fun a => (a, tab)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n next ih =>
    change runCore ip gv x L (((SignPort F G).query (.inl n) : OracleComp (SignPort F G) _) >>= fun a => liftM (next a)) tab = _
    rw [core_bind]
    have query : runCore ip gv x L ((SignPort F G).query (.inl n)) tab =
        (fun a => (a, tab)) <$> (unifSpec.query n : ProbComp _) := by
      simp only [runCore, liftToSignHash, simulateQ_spec_query, liftToSignHashImpl, checkedShared,
        StateT.run_lift, bind_pure_comp]
      rfl
    rw [query, bind_map_left, map_bind]
    exact bind_congr ih

private theorem core_sign (msgs : List F) (tab : ScalarTable F) :
    runCore ip gv x L ((SignPort F G).query (.inr msgs)) tab = (coreSignTyped ip gv x L msgs).run tab := by
  simp only [runCore, liftToSignHash, simulateQ_spec_query, liftToSignHashImpl, checkedShared]

private def issuerUpdate (st : RState F Lbl) (msgs : List F) : Option (G × F) → (Option F × List G) × RState F Lbl
  | none => ((none, []), st)
  | some (a, e) => ((some e, [a]), ⟨Function.update st.eCache msgs (some e), st.h2c,
      st.issued ++ [(1 + n0 + st.count, e)], st.count + 1, st.slot⟩)

omit [Field F] [Module F G] [SampleableType F] [DecidableEq G] in
private theorem ingress_issue (st : RState F Lbl) (msgs : List F) (hl : msgs.length = L) :
    (((ingress L n0 nh genLbl points).step (.issue msgs)).run st) =
      match st.eCache msgs with
      | some e => pure ((some e, []), st)
      | none => issuerUpdate n0 st msgs <$> ((SignPort F G).query (.inr msgs) : OracleComp (SignPort F G) _) := by
  simp only [ingress, rejectWrongArity, envS, sStep, StateT.run, hl, ite_true]
  cases hs : st.eCache msgs with
  | some e => rfl
  | none =>
    change ((liftM ((SignPort F G).query (.inr msgs)) : OracleComp (SignPort F G) _) >>= fun sig => _) = _
    change _ = issuerUpdate n0 st msgs <$> ((SignPort F G).query (.inr msgs) : OracleComp (SignPort F G) _)
    rw [← bind_pure_comp]
    exact bind_congr (fun z => by rcases z with _ | ⟨_, _⟩ <;> rfl)

private theorem core_denied_map (msgs : List F) (tab : ScalarTable F) (denied : allowed ip gv x L msgs = false) :
    (fun z => (none, z.2)) <$> (coreSignTyped ip gv x L msgs).run tab = (coreSignTyped ip gv x L msgs).run tab := by
  rw [coreSignTyped_run_denied ip gv x L msgs tab denied]
  split <;> simp [Functor.map_map]

private theorem ingress_core_issue (st : RState F Lbl) (tab : ScalarTable F) (msgs : List F) (hl : msgs.length = L)
    (eligible : eligibleReplies ip gv x L st) :
    runCore ip gv x L (((forwardDeniedEnv (allowed ip gv x L) (ingress L n0 nh genLbl points)).step (.issue msgs)).run st) tab =
      runCore ip gv x L (((ingress L n0 nh genLbl points).step (.issue msgs)).run st) tab := by
  cases h : allowed ip gv x L msgs with
  | true => simp [forwardDeniedEnv, StateT.run, h]
  | false =>
    rw [ingress_issue L n0 nh genLbl points st msgs hl, eligible msgs h]
    change runCore ip gv x L (if allowed ip gv x L msgs then _ else _) tab = _
    simp only [h, Bool.false_eq_true, ite_false]
    change runCore ip gv x L ((fun _ => (((none : Option F), ([] : List G)), st)) <$>
        ((SignPort F G).query (.inr msgs) : OracleComp (SignPort F G) _)) tab =
      runCore ip gv x L (issuerUpdate n0 st msgs <$> ((SignPort F G).query (.inr msgs) : OracleComp (SignPort F G) _)) tab
    simp only [core_map]
    rw [core_sign ip gv x L msgs tab]
    change (fun z : Option (G × F) × ScalarTable F => ((((none : Option F), ([] : List G)), st), z.2)) <$>
        (coreSignTyped ip gv x L msgs).run tab =
      (fun z => (issuerUpdate n0 st msgs z.1, z.2)) <$> (coreSignTyped ip gv x L msgs).run tab
    conv_lhs => rw [← core_denied_map ip gv x L msgs tab h, Functor.map_map]
    conv_rhs => rw [← core_denied_map ip gv x L msgs tab h, Functor.map_map]
    rfl

private theorem ingress_core_issue_eligible (st : RState F Lbl) (tab : ScalarTable F) (msgs : List F) (hl : msgs.length = L)
    (eligible : eligibleReplies ip gv x L st) (z : ((Option F × List G) × RState F Lbl) × ScalarTable F)
    (hz : z ∈ support (runCore ip gv x L (((ingress L n0 nh genLbl points).step (.issue msgs)).run st) tab)) :
    eligibleReplies ip gv x L z.1.2 := by
  rw [ingress_issue L n0 nh genLbl points st msgs hl] at hz
  cases hs : st.eCache msgs with
  | some e =>
    rw [hs] at hz
    change z ∈ support (pure (((some e, []), st), tab) : ProbComp _) at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact eligible
  | none =>
    rw [hs] at hz
    change z ∈ support (runCore ip gv x L (issuerUpdate n0 st msgs <$>
      ((SignPort F G).query (.inr msgs) : OracleComp (SignPort F G) _)) tab) at hz
    rw [core_map, core_sign, support_map] at hz
    obtain ⟨⟨answer, tab'⟩, hanswer, rfl⟩ := hz
    rcases answer with _ | ⟨a, e⟩
    · exact eligible
    · have hallow : allowed ip gv x L msgs = true := by
        cases h : allowed ip gv x L msgs with
        | true => rfl
        | false =>
          have hs := coreSignTyped_run_denied ip gv x L msgs tab h
          rw [hs] at hanswer
          split at hanswer
          · simp at hanswer
          · simp at hanswer
      intro v denied
      have ne : v ≠ msgs := fun eq => by rw [eq, hallow] at denied; contradiction
      simpa [issuerUpdate, Function.update_of_ne ne] using eligible v denied

variable {Raw : Fin L → Type}
variable (enc : (j : Fin L) → Raw j → F) (A : AlgStarSetting F G m Stmt Proof Commit H Out)

private abbrev RunState := GState F G H (RState F Lbl × List (RawIssueAttempt Raw F))

private theorem core_raw_step (q : (RawSpec F G H Lbl enc).Domain) (st : RunState L (F := F) (G := G) (H := H) (Raw := Raw) (Lbl := Lbl))
    (tab : ScalarTable F) (eligible : eligibleReplies ip gv x L st.envState.1) :
    runCore ip gv x L ((rawGameHandler enc A (forwardDeniedEnv (allowed ip gv x L) (ingress L n0 nh genLbl points)) q).run st) tab =
      runCore ip gv x L ((rawGameHandler enc A (ingress L n0 nh genLbl points) q).run st) tab := by
  rcases q with ⟨⟨r, gs⟩, cs⟩
  cases r with
  | hash key => cases h : st.cache (key, gs ()) <;> simp [rawGameHandler, encodeExplained, RawRequest.encoded, handler, StateT.run, GState.mapEnv, h]
  | coins n => rfl
  | h2c l => rfl
  | issue v =>
    simp only [rawGameHandler, encodeExplained, RawRequest.encoded, handler, StateT.run, GState.mapEnv,
      bind_assoc, pure_bind, core_bind]
    have hl : (encodeVector enc v).length = L := List.length_ofFn
    exact congrArg (fun p => p >>= _)
      (ingress_core_issue ip gv x L n0 nh genLbl points st.envState.1 tab (encodeVector enc v) hl eligible)

private theorem core_raw_step_eligible (q : (RawSpec F G H Lbl enc).Domain) (st : RunState L (F := F) (G := G) (H := H) (Raw := Raw) (Lbl := Lbl))
    (tab : ScalarTable F) (eligible : eligibleReplies ip gv x L st.envState.1)
    (z : ((RawSpec F G H Lbl enc).Range q × RunState L (F := F) (G := G) (H := H) (Raw := Raw) (Lbl := Lbl)) × ScalarTable F)
    (hz : z ∈ support (runCore ip gv x L ((rawGameHandler enc A (ingress L n0 nh genLbl points) q).run st) tab)) :
    eligibleReplies ip gv x L z.1.2.envState.1 := by
  rcases q with ⟨⟨r, gs⟩, cs⟩
  cases r with
  | hash key =>
    cases h : st.cache (key, gs ()) with
    | none =>
      let wrap (a : F) : (RawSpec F G H Lbl enc).Range ⟨⟨.hash key, gs⟩, cs⟩ × RunState L :=
        (⟨a, fun _ => []⟩, { st with cache := Function.update st.cache (key, gs ()) (some ⟨a,
          if gs () = A.groupsOf key then some (cs (), st.basis.length) else none⟩) })
      simp only [rawGameHandler, encodeExplained, RawRequest.encoded, handler, StateT.run, GState.mapEnv, h,
        recordRawRequest, bind_pure_comp, Functor.map_map] at hz
      change z ∈ support (runCore ip gv x L (wrap <$> (liftM ($ᵗ F) : OracleComp (SignPort F G) F)) tab) at hz
      rw [core_map, core_coins, Functor.map_map, support_map] at hz
      obtain ⟨a, _, rfl⟩ := hz
      exact eligible
    | some row =>
      simp only [rawGameHandler, encodeExplained, RawRequest.encoded, handler, StateT.run, GState.mapEnv, h,
        recordRawRequest, pure_bind] at hz
      change z ∈ support (pure ((⟨row.chal, fun _ => []⟩, st), tab) : ProbComp _) at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact eligible
  | h2c lbl =>
    cases h : st.envState.1.h2c lbl <;>
      simp only [rawGameHandler, encodeExplained, RawRequest.encoded, handler, StateT.run, GState.mapEnv,
        ingress, rejectWrongArity, envS, sStep, h, pure_bind, recordRawRequest, runCore, liftToSignHash,
        simulateQ_pure] at hz <;>
      change z ∈ support (pure _ : ProbComp _) at hz <;>
      simp only [support_pure, Set.mem_singleton_iff] at hz <;> subst z <;> exact eligible
  | coins n =>
    let wrap (a : Fin (n + 1)) : (RawSpec F G H Lbl enc).Range ⟨⟨.coins n, gs⟩, cs⟩ × RunState L :=
      (⟨a, fun _ => []⟩, { st with basis := st.basis ++ [] })
    simp only [rawGameHandler, encodeExplained, RawRequest.encoded, handler, StateT.run, GState.mapEnv,
      ingress, rejectWrongArity, envS, sStep, recordRawRequest, bind_pure_comp, Functor.map_map] at hz
    change z ∈ support (runCore ip gv x L (wrap <$> (liftM ($ᵗ (Fin (n + 1))) : OracleComp (SignPort F G) _)) tab) at hz
    rw [core_map, core_coins, Functor.map_map, support_map] at hz
    obtain ⟨a, _, rfl⟩ := hz
    exact eligible
  | issue v =>
    let wrap (z : (Option F × List G) × RState F Lbl) :
        (RawSpec F G H Lbl enc).Range ⟨⟨.issue v, gs⟩, cs⟩ × RunState L :=
      (⟨z.1.1, fun _ => z.1.2⟩, ⟨st.basis ++ z.1.2, st.cache, z.2, recordRawRequest enc st.envState.2 (.issue v : RawRequest H Lbl Raw) z.1.1⟩)
    simp only [rawGameHandler, encodeExplained, RawRequest.encoded, handler, StateT.run, GState.mapEnv,
      bind_pure_comp, Functor.map_map] at hz
    change z ∈ support (runCore ip gv x L (wrap <$>
        (((ingress L n0 nh genLbl points).step (.issue (encodeVector enc v))).run st.envState.1)) tab) at hz
    erw [core_map, support_map] at hz
    obtain ⟨entry, hentry, rfl⟩ := hz
    have hl : (encodeVector enc v).length = L := List.length_ofFn
    exact ingress_core_issue_eligible ip gv x L n0 nh genLbl points st.envState.1 tab (encodeVector enc v) hl eligible entry hentry

private abbrev RawState := RunState L (F := F) (G := G) (H := H) (Raw := Raw) (Lbl := Lbl)

private noncomputable abbrev rawLeft := QueryImpl.nest
  (publicRawHandler enc A (forwardDeniedEnv (allowed ip gv x L) (ingress L n0 nh genLbl points)))
  (checkedShared ip gv x L)

private noncomputable abbrev rawRight := QueryImpl.nest
  (publicRawHandler enc A (ingress L n0 nh genLbl points)) (checkedShared ip gv x L)

private theorem core_public_step (q : (PublicRawSpec F G H Lbl enc).Domain) (st : RawState L) (tab : ScalarTable F)
    (eligible : eligibleReplies ip gv x L st.envState.1) :
    (rawLeft ip gv x L n0 nh genLbl points enc A q).run (st, tab) =
      (rawRight ip gv x L n0 nh genLbl points enc A q).run (st, tab) := by
  rcases q with ⟨⟨r, gs⟩, cs⟩
  cases r with
  | inr key => rfl
  | inl r =>
    rw [nest_run, nest_run]
    exact congrArg (fun p => _ <$> p)
      (core_raw_step ip gv x L n0 nh genLbl points enc A ⟨⟨r, gs⟩, cs⟩ st tab eligible)

private theorem core_public_step_eligible (q : (PublicRawSpec F G H Lbl enc).Domain) (st : RawState L) (tab : ScalarTable F)
    (eligible : eligibleReplies ip gv x L st.envState.1) (z : (PublicRawSpec F G H Lbl enc).Range q × RawState L × ScalarTable F)
    (hz : z ∈ support ((rawRight ip gv x L n0 nh genLbl points enc A q).run (st, tab))) :
    eligibleReplies ip gv x L z.2.1.envState.1 := by
  rcases q with ⟨⟨r, gs⟩, cs⟩
  cases r with
  | inl r =>
    rw [nest_run, support_map] at hz
    obtain ⟨entry, hentry, rfl⟩ := hz
    exact core_raw_step_eligible ip gv x L n0 nh genLbl points enc A ⟨⟨r, gs⟩, cs⟩ st tab eligible entry hentry
  | inr key =>
    rw [nest_run] at hz
    change z ∈ support ((fun a => (a.1.1, a.1.2, a.2)) <$>
        (simulateQ (checkedShared ip gv x L)
          ((liftM ((SignHashSpec F G).query (.inr (.inl key))) : OracleComp (SignHashSpec F G) _) >>=
            fun a => pure (⟨a, fun _ => []⟩, st))).run tab) at hz
    rw [bind_pure_comp, simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map, support_map] at hz
    obtain ⟨entry, _, rfl⟩ := hz
    exact eligible

private theorem core_public_program (p : OracleComp (PublicRawSpec F G H Lbl enc) α) (st : RawState L) (tab : ScalarTable F)
    (eligible : eligibleReplies ip gv x L st.envState.1) :
    (simulateQ (rawLeft ip gv x L n0 nh genLbl points enc A) p).run (st, tab) =ᵈ
      (simulateQ (rawRight ip gv x L n0 nh genLbl points enc A) p).run (st, tab) := by
  induction p using OracleComp.inductionOn generalizing st tab with
  | pure _ => rfl
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [core_public_step ip gv x L n0 nh genLbl points enc A q st tab eligible]
    refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    exact ih z.1 z.2.1 z.2.2 (core_public_step_eligible ip gv x L n0 nh genLbl points enc A q st tab eligible z hz)

/-- The actual shared CoreSign handler gives the same complete signing state,
verifier output and chronological log with either typed ingress. The ordinary
memo starts empty and can never contain a success at an ineligible vector. -/
theorem coreSign_issuanceIngress_law (P : PublicRawProver F G H Lbl enc Input Out) (inp : Input)
    (gens : List G) (tab : ScalarTable F) :
    (simulateQ (checkedShared ip gv x L) (publicRawAlgRun enc A
        (forwardDeniedEnv (signEligible ip gv x L) (rejectWrongArity L (envS n0 nh genLbl points))) P inp gens)).run tab =ᵈ
      (simulateQ (checkedShared ip gv x L)
        (publicRawAlgRun enc A (rejectWrongArity L (envS n0 nh genLbl points)) P inp gens)).run tab := by
  unfold publicRawAlgRun
  simp only [simulateQ_bind, StateT.run_bind]
  let body := P.main ⟨inp, fun _ => gens⟩
  let init : (RState F Lbl) := ⟨fun _ => none, genPos genLbl n0, [], 0, n0⟩
  let raw : RawState L (H := H) (Raw := Raw) := ⟨gens, fun _ => none, init, []⟩
  let E : Env (SignPort F G) G (EReq F Lbl) ERep := ingress L n0 nh genLbl points
  have initStep : (simulateQ (checkedShared ip gv x L) (liftToSignHash (pure init))).run tab = pure (init, tab) := rfl
  rw [initStep, pure_bind, pure_bind]
  change ((simulateQ (checkedShared ip gv x L) ((simulateQ (publicRawHandler enc A
    (forwardDeniedEnv (allowed ip gv x L) E)) body).run raw)).run tab >>= _) =ᵈ
      ((simulateQ (checkedShared ip gv x L) ((simulateQ (publicRawHandler enc A E) body).run raw)).run tab >>= _)
  rw [simulateQ_nest', simulateQ_nest', bind_map_left, bind_map_left]
  exact EvalDistEq.bind (core_public_program ip gv x L n0 nh genLbl points enc A body raw tab (fun _ _ => rfl)) (fun _ => EvalDistEq.rfl)

section Presentation

variable {G2 GT CtxB CtxR Inp : Type} {k : Nat}
variable [AddCommGroup G2] [Module F G2] [DecidableEq G2] [AddCommGroup GT] [Module F GT] [DecidableEq GT]
variable [DecidableEq CtxB] [DecidableEq CtxR]
variable (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
variable (schema : PresentationSchema F L) (ao : AnnexOut F G CtxB CtxR Out k)
variable (P : PublicRawProver F G (AnnexH F G CtxB CtxR) Lbl enc Inp Out)
variable (inp : G2 → Inp) (g : G)

/-- The actual public CoreSign presentation and the issuer with explicit
forwarding of ineligible vectors observe the same complete raw trial. -/
theorem coreSignProfilePresentationTrial_eq_public (hb : bp2 ≠ 0) :
    coreSignProfilePresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g =ᵈ
      coreSignPublicPresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g := by
  unfold coreSignProfilePresentationTrial coreSignPublicPresentationTrial coreSignTypedTrial
  apply EvalDistEq.bind_right
  intro y
  apply EvalDistEq.bind_right
  intro x
  let t := fun i : Fin (n0 + nh) => y i • g
  let gv := genVal g fun i : Fin n0 => t (Fin.castAdd nh i)
  let W := x • bp2
  let gens := ((honestEnv (G := G) schema.issuer 0 n0 nh genLbl).gens g t).map Prod.fst
  let A := annexAt pair bp2 W ao
  let E := rejectWrongArity L (envS (F := F) n0 nh genLbl t)
  let view := fun z : (AlgResult A × E.σ × List (RawIssueAttempt Raw F)) × ScalarTable F =>
    (⟨genVal g t, z.1.1.acc, z.1.1.out, z.1.2.2⟩ : RawPresentationView Raw F G Out)
  simp only [profilePresentationClient, publicPresentationClient, bind_pure_comp, simulateQ_map,
    StateT.run'_eq, StateT.run_map, Functor.map_map]
  change view <$> (simulateQ (checkedShared schema.issuer gv x L)
    (publicRawAlgRun enc A (forwardDeniedEnv (publicSignEligible schema.issuer gv L W) E) P (inp W) gens)).run (fun _ => none) =ᵈ
    view <$> (simulateQ (checkedShared schema.issuer gv x L) (publicRawAlgRun enc A E P (inp W) gens)).run (fun _ => none)
  rw [publicSignEligible_eq schema.issuer gv x L bp2 hb]
  exact (coreSign_issuanceIngress_law schema.issuer gv x L n0 nh genLbl t enc A P (inp W) gens (fun _ => none)).map view

end Presentation

end Agm.Bbs
