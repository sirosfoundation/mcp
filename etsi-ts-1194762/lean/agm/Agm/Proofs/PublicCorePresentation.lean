-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.PublicRawGame
import Agm.Proofs.GuardedKeyedUnforge

/-! # The real typed CoreSign presentation and its exact public-hash reduction -/
namespace Agm.Bbs

open OracleComp OracleSpec ENNReal

set_option maxHeartbeats 2400000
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

/-- The actual algebraic presentation invokes both typed CoreSign and the
public signing hash while running the usual four-port verifier. The view
carries the chronological raw attempts, including every refused request. -/
noncomputable def publicPresentationClient (base : G) (points : Fin (n0 + nh) → G) (W : G2) :
    OracleComp (SignHashSpec F G) (RawPresentationView Raw F G Out) := do
  let gens := ((honestEnv (G := G) schema.issuer 0 n0 nh genLbl).gens base points).map Prod.fst
  let (r, _, log) ← publicRawAlgRun enc (annexAt pair bp2 W ao) (rejectWrongArity L (envS n0 nh genLbl points)) P (inp W) gens
  pure ⟨genVal base points, r.acc, r.out, log⟩

/-- The real scalar CoreSign trial uses a shared, lazy signing-hash table. -/
noncomputable def coreSignPublicPresentationTrial : ProbComp (RawPresentationView Raw F G Out) :=
  coreSignTypedTrial schema.issuer L n0 nh g bp2 (publicPresentationClient pair bp2 schema n0 nh genLbl ao enc P inp)

/-- This is the extracted, public-input-only key-recovery attack of the exact
checked public presentation. It simulates the separated public hash. -/
noncomputable def coreSignPublicKeyRecovery : ProbComp Bool :=
  keyRecExperiment schema.issuer n0 nh g bp2 (signingHashKeyRecovery bp2 (fun base points W =>
    simulateQ (checkedSignInterface L W) (publicPresentationClient pair bp2 schema n0 nh genLbl ao enc P inp base points W)))

/-- The ordinary external signing experiment on independently simulated public
hash cells, with the public arity, key and numerator filter. -/
noncomputable def guardedOrdinaryPublicPresentationTrial : ProbComp (RawPresentationView Raw F G Out) :=
  publicHashSigningTrial schema.issuer false n0 nh g bp2 (fun base points pub =>
    simulateQ (staticSignFilter (publicSignEligible schema.issuer
      (genVal base fun i : Fin n0 => points (Fin.castAdd nh i)) L pub))
      (publicPresentationClient pair bp2 schema n0 nh genLbl ao enc P inp base points pub))

variable [Fintype F]

/-- Any event of the actual typed shared-hash presentation is bounded by the
same event of the independent ordinary signing experiment, plus the explicit
key-recovery residual and zero-scalar refusal loss. -/
theorem coreSignPublicPresentation_event (hb : bp2 ≠ 0) (qs : Nat)
    (hqs : ∀ (W : G2) (gs : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gs⟩)
      (fun q => q.value.data.elim (fun r => isIssueReq (r.encoded enc)) (fun _ => false)) qs)
    (win : RawPresentationView Raw F G Out → Prop) :
    Pr{let row ← coreSignPublicPresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g}[win row] ≤
      Pr{let row ← guardedOrdinaryPublicPresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g}[win row] +
      Pr{let b ← coreSignPublicKeyRecovery pair bp2 schema n0 nh genLbl ao enc P inp g}[b = true] +
      (qs : ℝ≥0∞) / Fintype.card F := by
  apply coreSignTypedTrial_ordinary _ _ _ _ _ _ hb _ qs _ win
  intro base points W
  unfold publicPresentationClient
  rw [bind_pure_comp, isQueryBoundP_map_iff]
  exact publicRawAlgRun_issuerBudget enc (annexAt pair bp2 W ao) genLbl points P (inp W) _ qs (hqs W _)

/-- In particular, use the actual typed raw-and-range presentation success
predicate without assuming the encoder injective or dropping its history. -/
theorem coreSignPublicPresentation_rawWin (hb : bp2 ≠ 0) (qs : Nat)
    (hqs : ∀ (W : G2) (gs : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gs⟩)
      (fun q => q.value.data.elim (fun r => isIssueReq (r.encoded enc)) (fun _ => false)) qs) :
    Pr{let row ← coreSignPublicPresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g}[RawPresentationWin ao wire enc publicValue schema row.generator row.accepted row.output row.history] ≤
      Pr{let row ← guardedOrdinaryPublicPresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g}[RawPresentationWin ao wire enc publicValue schema row.generator row.accepted row.output row.history] +
      Pr{let b ← coreSignPublicKeyRecovery pair bp2 schema n0 nh genLbl ao enc P inp g}[b = true] +
      (qs : ℝ≥0∞) / Fintype.card F :=
  coreSignPublicPresentation_event pair bp2 schema n0 nh genLbl ao enc P inp g hb qs hqs _

variable [∀ j, DecidableEq (Raw j)]

/-- Account for an explicit raw disclosure collision in the actual shared
CoreSign trial. The remaining success event is the scalar presentation
forgery in the guarded ordinary signer experiment. -/
theorem coreSignPublicPresentation_scalarLoss (hb : bp2 ≠ 0) (qs : Nat)
    (visible : ∀ o j a, publicValue o j = some a →
      (ao.stmtB o).disclosed.getD j.val none = some (enc j a))
    (hqs : ∀ (W : G2) (gs : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gs⟩)
      (fun q => q.value.data.elim (fun r => isIssueReq (r.encoded enc)) (fun _ => false)) qs) :
    let actual := coreSignPublicPresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g
    let ordinary := guardedOrdinaryPublicPresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g
    Pr{let row ← actual}[RawPresentationWin ao wire enc publicValue schema row.generator row.accepted row.output row.history] ≤
      Pr{let row ← ordinary}[PresentationWin schema row.generator ao wire row.accepted row.output (encodeAttempts enc row.history)] +
      Pr{let b ← coreSignPublicKeyRecovery pair bp2 schema n0 nh genLbl ao enc P inp g}[b = true] +
      (qs : ℝ≥0∞) / Fintype.card F +
      Pr{let row ← actual}[(findDisclosedCollision enc publicValue row.history row.output).isSome] := by
  intro actual ordinary
  have split := rawPresentation_loss ao wire enc publicValue actual schema
    RawPresentationView.generator RawPresentationView.accepted RawPresentationView.output RawPresentationView.history
    (fun row _ => visible row.output)
  exact split.trans (add_le_add (coreSignPublicPresentation_event pair bp2 schema n0 nh genLbl ao enc P inp g hb qs hqs _) le_rfl)

end Agm.Bbs
