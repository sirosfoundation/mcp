-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.ForwardDeniedCoreSign
import Agm.Proofs.GuardedKeyedUnforge

/-! # Public signing-hash unforgeability of the typed BBS and date presentation -/
namespace Agm.Bbs

open OracleComp OracleSpec ENNReal GroupModel.Interaction

set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

variable {F G G2 GT Lbl CtxB CtxR Out Inp : Type} {L k : Nat} {Raw : Fin L → Type}
variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G2] [Module F G2]
variable [AddCommGroup GT] [Module F GT] [DecidableEq G2]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT] [DecidableEq Lbl]
variable [DecidableEq CtxB] [DecidableEq CtxR] [SampleableType F]
variable (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
variable (schema : PresentationSchema F L) (n0 nh : Nat) (genLbl : List Lbl)
variable (ao : AnnexOut F G CtxB CtxR Out k) (wire : Fin k → Out → Nat)
variable (enc : (j : Fin L) → Raw j → F)
variable (publicValue : Out → (j : Fin L) → Option (Raw j))
variable (P : PublicRawProver F G (AnnexH F G CtxB CtxR) Lbl enc Inp Out)
variable (inp : G2 → Inp) (g : G)

/-- The issued values use the same generator prefix as the external scalar
signing trial. Impossible signatures still reach CoreSign and are logged. -/
noncomputable def profilePresentationClient (base : G) (points : Fin (n0 + nh) → G) (W : G2) :
    OracleComp (SignHashSpec F G) (RawPresentationView Raw F G Out) := do
  let gens := ((honestEnv (G := G) schema.issuer 0 n0 nh genLbl).gens base points).map Prod.fst
  let allow := publicSignEligible schema.issuer (genVal base fun i : Fin n0 => points (Fin.castAdd nh i)) L W
  let E := forwardDeniedEnv allow (rejectWrongArity L (envS n0 nh genLbl points))
  let (r, _, log) ← publicRawAlgRun enc (annexAt pair bp2 W ao) E P (inp W) gens
  pure ⟨genVal base points, r.acc, r.out, log⟩

/-- The actual scalar CoreSign profile, with adaptive access to its public
signing hash and the complete chronological issuance history. -/
noncomputable def coreSignProfilePresentationTrial : ProbComp (RawPresentationView Raw F G Out) :=
  coreSignTypedTrial schema.issuer L n0 nh g bp2 (profilePresentationClient pair bp2 schema n0 nh genLbl ao enc P inp)

/-- The key recovery attack induced by public queries to the shared hash. -/
noncomputable def coreSignProfileKeyRecovery : ProbComp Bool :=
  keyRecExperiment schema.issuer n0 nh g bp2 (signingHashKeyRecovery bp2 (fun base points W =>
    simulateQ (checkedSignInterface L W) (profilePresentationClient pair bp2 schema n0 nh genLbl ao enc P inp base points W)))

/-- The hop after separating the public signing hash and applying the
publicly computable eligibility filter and ordinary scalar signing oracle. -/
noncomputable def guardedOrdinaryProfilePresentationTrial : ProbComp (RawPresentationView Raw F G Out) :=
  publicHashSigningTrial schema.issuer false n0 nh g bp2 (fun base points pub =>
    simulateQ (staticSignFilter (publicSignEligible schema.issuer
      (genVal base fun i : Fin n0 => points (Fin.castAdd nh i)) L pub))
      (profilePresentationClient pair bp2 schema n0 nh genLbl ao enc P inp base points pub))

omit [AddCommGroup G2] [Module F G2] [AddCommGroup GT] [Module F GT] [DecidableEq G2] [DecidableEq G]
  [DecidableEq GT] [DecidableEq CtxB] [DecidableEq CtxR] in
private theorem generators_prefix (base : G) (points : Fin (n0 + nh) → G) (x : F) (i : Nat) (hi : i ≤ n0) :
    (((honestEnv (G := G) schema.issuer x n0 nh genLbl).gens base points).map Prod.fst).getD i 0 =
      genVal base (fun j : Fin n0 => points (Fin.castAdd nh j)) i := by
  cases i with
  | zero => rfl
  | succ j =>
    have hj : j < n0 := by omega
    have hAll : j < n0 + nh := by omega
    simp only [honestEnv, List.map_cons, List.map_map, List.getD, List.getElem?_cons_succ,
      List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
      genVal, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, tAt, Function.comp_apply,
      dite_eq_left hj, dite_eq_left hAll]
    rfl

omit [Module F G2] [AddCommGroup GT] [Module F GT] [DecidableEq GT] [DecidableEq CtxB] [DecidableEq CtxR] in
private theorem generator_guard (hwf : schema.WF n0) (base : G) (points : Fin (n0 + nh) → G) (x : F) (W : G2) :
    publicSignEligible schema.issuer
      (fun i => (((honestEnv (G := G) schema.issuer x n0 nh genLbl).gens base points).map Prod.fst).getD i 0) L W =
    publicSignEligible schema.issuer (genVal base (fun i : Fin n0 => points (Fin.castAdd nh i))) L W := by
  funext msgs
  unfold publicSignEligible
  rw [issuerB_congr schema.issuer _ (genVal base fun i : Fin n0 => points (Fin.castAdd nh i)) msgs
    (fun j hj => generators_prefix schema n0 nh genLbl base points x j (hwf.1.2 j hj).2)]

variable [Fintype F]

/-- The exact endpoint after the real CoreSign and public-hash hop is the
ideal keyed trial of the compiled algebraic source. The complete chronology,
including refused requests, survives the equality. -/
theorem guardedOrdinaryProfilePresentationTrial_law (hwf : schema.WF n0) :
    guardedOrdinaryProfilePresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g =ᵈ
      guardedKeyedPresentationTrial pair bp2 schema n0 nh genLbl ao enc (simulatePublicProver enc P) inp g := by
  unfold guardedOrdinaryProfilePresentationTrial publicHashSigningTrial guardedKeyedPresentationTrial
  simp only [Bool.false_eq_true, ite_false, StateT.run'_eq]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro x
  apply EvalDistEq.bind_right
  intro y
  let t := fun i : Fin (n0 + nh) => y i • g
  let gv := genVal g fun i : Fin n0 => t (Fin.castAdd nh i)
  let W := x • bp2
  let gens := ((honestEnv (G := G) schema.issuer x n0 nh genLbl).gens g t).map Prod.fst
  let allow := publicSignEligible schema.issuer gv L W
  let E := guardIssuerEnv allow (rejectWrongArity L (envS (F := F) n0 nh genLbl t))
  let A := annexAt pair bp2 W ao
  let S := simulatePublicProver enc P
  let run := rawAlgRun enc A E S (inp W) gens
  let observe := fun z : (AlgResult A × E.σ × List (RawIssueAttempt Raw F)) =>
    (⟨genVal g t, z.1.acc, z.1.out, z.2.2⟩ : RawPresentationView Raw F G Out)
  have he : simulateQ (staticSignFilter allow) (profilePresentationClient pair bp2 schema n0 nh genLbl ao enc P inp g t W) =
      observe <$> publicRawAlgRun enc A E P (inp W) gens := by
    unfold profilePresentationClient
    rw [bind_pure_comp, simulateQ_map]
    erw [forwardDenied_publicRawAlgRun enc A n0 nh genLbl t allow P (inp W) gens]
  have guarded : publicSignEligible schema.issuer (fun i => gens.getD i 0) L W = allow :=
    generator_guard schema n0 nh genLbl hwf g t x W
  change Prod.fst <$> (simulateQ (splitSignHash schema.issuer gv x) (simulateQ (staticSignFilter allow)
    (profilePresentationClient pair bp2 schema n0 nh genLbl ao enc P inp g t W))).run (fun _ => none, fun _ => none) =ᵈ _
  rw [he, simulateQ_map, StateT.run_map, Functor.map_map]
  have hCoins (n : Nat) (st : E.σ) : (E.step (.coins n)).run st =
      (fun a => ((a, []), st)) <$> (liftM ($ᵗ (Fin (n + 1))) : OracleComp (SignPort F G) _) := by
    change ((liftM ($ᵗ (Fin (n + 1))) : OracleComp (SignPort F G) _) >>= fun a => pure ((a, []), st)) = _
    rw [bind_pure_comp]
  have hComp := (publicRawAlgRun_split enc A E (signImpl schema.issuer gv x) hCoins P (inp W) gens
    (fun _ => none)).map (fun z => observe z.1)
  have hKey := congrArg (fun q => (fun z => observe z.1) <$> q)
    (keyedCoinsClient_slice schema.issuer gv x run (fun _ => none))
  simp only [Functor.map_map, Prod.map, id] at hComp hKey ⊢
  refine hComp.trans ?_
  change _ =ᵈ ((simulateQ (signingWithCoins (keyedSignImpl schema.issuer gv x))
    (rawAlgRun enc A (guardIssuerEnv (publicSignEligible schema.issuer (fun i => gens.getD i 0) L W)
      (rejectWrongArity L (envS (F := F) n0 nh genLbl t))) S (inp W) gens)).run (fun _ => none) >>= fun z => pure (observe z.1))
  rw [guarded, bind_pure_comp]
  rw [hKey]
  rfl

private theorem coreSignProfilePresentation_event (hb : bp2 ≠ 0) (qs : Nat)
    (hqs : ∀ (W : G2) (gs : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gs⟩)
      (fun q => q.value.data.elim (fun r => isIssueReq (r.encoded enc)) (fun _ => false)) qs)
    (win : RawPresentationView Raw F G Out → Prop) :
    Pr{let row ← coreSignProfilePresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g}[win row] ≤
      Pr{let row ← guardedOrdinaryProfilePresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g}[win row] +
      Pr{let b ← coreSignProfileKeyRecovery pair bp2 schema n0 nh genLbl ao enc P inp g}[b = true] +
      (qs : ℝ≥0∞) / Fintype.card F := by
  apply coreSignTypedTrial_ordinary _ _ _ _ _ _ hb _ qs _ win
  intro base points W
  unfold profilePresentationClient
  rw [bind_pure_comp, isQueryBoundP_map_iff]
  apply forwardDenied_issuerBudget _ _ _ _ _ _ _ _ _ _ _
  exact hqs W _

open Classical in
private theorem ordinaryProfilePresentation_scalar (hwf : schema.WF n0) :
    let S := encodeAlgProver enc (guardedPresentationProver schema enc (simulatePublicProver enc P))
    let pub := fun W => (W, inp W)
    Pr{let row ← guardedOrdinaryProfilePresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g}[
      PresentationWin schema row.generator ao wire row.accepted row.output (encodeAttempts enc row.history)] =
      Pr{let b ← presentationUnforgeExp pair bp2 schema n0 nh genLbl ao wire S pub g}[b = true] := by
  intro S pub
  let compiled := simulatePublicProver enc P
  let guarded : RawAlgProver F G (AnnexH F G CtxB CtxR) Lbl enc (G2 × Inp) Out :=
    guardedPresentationProver schema enc compiled
  let ideal := guardedKeyedPresentationTrial pair bp2 schema n0 nh genLbl ao enc compiled inp g
  let target := keyedPresentationTrial pair bp2 schema n0 nh genLbl ao enc guarded pub g
  let win := fun (row : RawPresentationView Raw F G Out) =>
    PresentationWin schema row.generator ao wire row.accepted row.output (encodeAttempts enc row.history)
  let keep := fun (row : RawPresentationView Raw F G Out) => { row with history := successfulRawHistory row.history }
  have exactKeep : keep <$> ideal = keep <$> target :=
    guardedKeyedPresentationTrial_view pair bp2 schema n0 nh genLbl ao enc compiled inp g
  have keepWin (row : RawPresentationView Raw F G Out) : win (keep row) = win row := by
    simp only [win, keep, PresentationWin, signedVectors_encodeAttempts, rawSignedVectors_successful]
  have viewWin := congrArg (fun pc => Pr{let row ← pc}[win row]) exactKeep
  simp only [prEvent_norm, keepWin] at viewWin
  have scalar := (keyedPresentationTrial_scalar pair bp2 schema n0 nh genLbl ao wire enc guarded pub g hwf.1).prEvent_eq (· = true)
  simp only [prEvent_norm, decide_eq_true_eq] at scalar
  change Pr{let row ← guardedOrdinaryProfilePresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g}[win row] = _
  exact ((guardedOrdinaryProfilePresentationTrial_law pair bp2 schema n0 nh genLbl ao enc P inp g hwf).prEvent_eq win).trans
    (viewWin.trans scalar)

variable [∀ j, DecidableEq (Raw j)]

/-- The actual scalar CoreSign profile satisfies the typed BBS and date
presentation bound. The signer forwards all attempts, including identity
numerators, and shares its signing hash with the public port. The bound names
all four AGM reductions, the signing-hash key recovery experiment, and the
explicit disclosure collision measured in the original shared-hash run. -/
theorem coreSignProfileAnnexPresentationUnforgeability (q qs : Nat)
    (hg : g ≠ 0) (hbp2 : bp2 ≠ 0) (hwf : schema.WF n0) (hF : 2 ^ 66 ≤ Fintype.card F)
    (hpair : ∀ a : G, pair a bp2 = 0 → a = 0)
    (visible : ∀ o j a, publicValue o j = some a →
      (ao.stmtB o).disclosed.getD j.val none = some (enc j a))
    (hq : ∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun q => q.value.data.elim (fun r => (r.encoded enc).isHash) (fun _ => false)) q)
    (hqs : ∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun q => q.value.data.elim (fun r => isIssueReq (r.encoded enc)) (fun _ => false)) qs)
    (hnh : ∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun q => q.value.data.elim (fun r => isH2cReq (r.encoded enc)) (fun _ => false)) nh) :
    let S := encodeAlgProver enc (guardedPresentationProver schema enc (simulatePublicProver enc P))
    let pub := fun W => (W, inp W)
    let actual := coreSignProfilePresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g
    Pr{let row ← actual}[RawPresentationWin ao wire enc publicValue schema row.generator row.accepted row.output row.history] ≤
      Pr{let b ← (fixedArityForgeExperiment schema.issuer n0 nh g bp2
        (presentationSignatureReduction pair bp2 n0 nh genLbl ao S pub))}[b = true] +
      Pr{let b ← presentationBasisDLExperiment pair bp2 schema n0 nh genLbl ao S pub g}[b = true] +
      Pr{let b ← (keyRecExperiment schema.issuer n0 nh g bp2
        (annexKeyRecReduction pair bp2 schema.issuer n0 nh genLbl ao S pub))}[b = true] +
      Pr{let b ← presentationMeaningDLExperiment pair bp2 schema n0 nh genLbl ao S pub g wire}[b = true] +
      ((q + k + 3 + qs * qs : Nat) : ℝ≥0∞) / Fintype.card F +
      Pr{let b ← coreSignProfileKeyRecovery pair bp2 schema n0 nh genLbl ao enc P inp g}[b = true] +
      (qs : ℝ≥0∞) / Fintype.card F +
      Pr{let row ← actual}[(findDisclosedCollision enc publicValue row.history row.output).isSome] := by
  intro S pub actual
  let compiled := simulatePublicProver enc P
  let guarded : RawAlgProver F G (AnnexH F G CtxB CtxR) Lbl enc (G2 × Inp) Out :=
    guardedPresentationProver schema enc compiled
  have queryBudget (charge : Req (AnnexH F G CtxB CtxR) (EReq F Lbl) → Bool) (bound : Nat)
      (hc : ∀ n : Nat, charge (.env (.coins n)) = false)
      (hb : ∀ (W : G2) (gs : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gs⟩)
        (fun q => q.value.data.elim (fun r => charge (r.encoded enc)) (fun _ => false)) bound)
      (W : G2) (gs : List G) : IsQueryBoundP (S.main ⟨pub W, fun _ => gs⟩)
        (fun q => charge q.value.data = true) bound := by
    apply encodedClient_budget enc _ _ bound
    apply guardedPresentationProver_budget schema enc compiled inp W gs charge bound
    exact compilePublic_budget enc _ (fun _ => none) (fun r => charge (r.encoded enc)) bound hc (hb W gs)
  have scalar := annexPresentationUnforgeability pair bp2 schema n0 nh genLbl ao wire S pub g
    q qs hg hbp2 hwf hF hpair
    (fun W gs => encodedClient_admitsArity enc (guarded.main ⟨pub W, fun _ => gs⟩))
    (queryBudget Req.isHash q (fun _ => rfl) hq)
    (queryBudget isIssueReq qs (fun _ => rfl) hqs)
    (queryBudget isH2cReq nh (fun _ => rfl) hnh)
  have reduced := coreSignProfilePresentation_event pair bp2 schema n0 nh genLbl ao enc P inp g hbp2 qs hqs
    (fun row => PresentationWin schema row.generator ao wire row.accepted row.output (encodeAttempts enc row.history))
  rw [ordinaryProfilePresentation_scalar pair bp2 schema n0 nh genLbl ao wire enc P inp g hwf] at reduced
  have split := rawPresentation_loss ao wire enc publicValue actual schema
    RawPresentationView.generator RawPresentationView.accepted RawPresentationView.output RawPresentationView.history
    (fun row _ => visible row.output)
  exact split.trans (add_le_add (reduced.trans (add_le_add (add_le_add scalar le_rfl) le_rfl)) le_rfl)

end Agm.Bbs
