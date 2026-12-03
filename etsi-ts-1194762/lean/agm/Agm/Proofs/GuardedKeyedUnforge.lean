-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.GuardedRawGame
import Agm.Proofs.GuardedPublicSigning

/-! # The named BBS-and-date reductions for the guarded typed algebraic client -/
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
variable (P : RawAlgProver F G (AnnexH F G CtxB CtxR) Lbl enc Inp Out)
variable (inp : G2 → Inp) (g : G)

/-- The guarded source prover can inspect the public key and the original
public generator list. Its underlying algebraic request and explanation are
otherwise exactly those of the source client. -/
def guardedPresentationProver : RawAlgProver F G (AnnexH F G CtxB CtxR) Lbl enc (G2 × Inp) Out where
  main v := (allowedAlgProver enc
    (fun raw => publicSignEligible schema.issuer (fun i => (v.groups ()).getD i 0) L v.data.1 (encodeVector enc raw)) P).main
      ⟨v.data.2, v.groups⟩
  algebraic v := (allowedAlgProver enc
    (fun raw => publicSignEligible schema.issuer (fun i => (v.groups ()).getD i 0) L v.data.1 (encodeVector enc raw)) P).algebraic
      ⟨v.data.2, v.groups⟩

omit [Module F G2] [DecidableEq F] [DecidableEq Lbl] [DecidableEq CtxB] [DecidableEq CtxR] [SampleableType F] in
/-- Guarding the typed algebraic client maintains all three annex query budgets. -/
theorem guardedPresentationProver_budget (W : G2) (gs : List G)
    (charged : Req (AnnexH F G CtxB CtxR) (EReq F Lbl) → Bool) (bound : Nat)
    (h : IsQueryBoundP (P.main ⟨inp W, fun _ => gs⟩) (fun q => charged (q.value.data.encoded enc) = true) bound) :
    IsQueryBoundP ((guardedPresentationProver schema enc P).main ⟨(W, inp W), fun _ => gs⟩)
      (fun q => charged (q.value.data.encoded enc) = true) bound := by
  exact filterIssuer_budget enc _ _ (fun r => charged (r.encoded enc)) bound h

/-- The split-cache ideal presentation issues through the public guard and
keeps the original chronology, including failed attempts. -/
noncomputable def guardedKeyedPresentationTrial : ProbComp (RawPresentationView Raw F G Out) := do
  let x ← $ᵗ F
  let y ← $ᵗ (Fin (n0 + nh) → F)
  let t := fun i => y i • g
  let gv := genVal g fun i : Fin n0 => t (Fin.castAdd nh i)
  let W := x • bp2
  let gens := ((honestEnv (G := G) schema.issuer x n0 nh genLbl).gens g t).map Prod.fst
  let allowed := publicSignEligible schema.issuer (fun i => gens.getD i 0) L W
  let env := guardIssuerEnv allowed (rejectWrongArity L (envS n0 nh genLbl t))
  let run := rawAlgRun enc (annexAt pair bp2 W ao) env P (inp W) gens
  let ((r,_,log),_) ← (simulateQ (signingWithCoins (keyedSignImpl schema.issuer gv x)) run).run (fun _ => none)
  pure ⟨genVal g t, r.acc, r.out, log⟩

private def keepView (z : RawPresentationView Raw F G Out) : RawPresentationView Raw F G Out :=
  { z with history := successfulRawHistory z.history }

/-- The projected complete issuance histories agree exactly once unsuccessful
entries are erased on both sides. Decisions and extraction are preserved. -/
theorem guardedKeyedPresentationTrial_view :
    keepView <$> guardedKeyedPresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g =
      keepView <$> keyedPresentationTrial pair bp2 schema n0 nh genLbl ao enc
        (guardedPresentationProver schema enc P) (fun W => (W, inp W)) g := by
  unfold guardedKeyedPresentationTrial keyedPresentationTrial
  simp only [map_bind, bind_pure_comp]
  apply bind_congr
  intro x
  apply bind_congr
  intro y
  let t := fun i : Fin (n0 + nh) => y i • g
  let gv := genVal g fun i : Fin n0 => t (Fin.castAdd nh i)
  let W := x • bp2
  let gens := ((honestEnv (G := G) schema.issuer x n0 nh genLbl).gens g t).map Prod.fst
  let allowed := publicSignEligible schema.issuer (fun i => gens.getD i 0) L W
  let env := rejectWrongArity L (envS (F := F) n0 nh genLbl t)
  have he := guardedRawAlgRun enc allowed (annexAt pair bp2 W ao) env P (inp W) gens
  have h (run : OracleComp (SignPort F G)
      (AlgResult (annexAt pair bp2 W ao) × RState F Lbl × List (RawIssueAttempt Raw F))) :
      (fun z => (z.1.1, z.1.2.1, successfulRawHistory z.1.2.2)) <$>
        (simulateQ (signingWithCoins (keyedSignImpl schema.issuer gv x)) run).run (fun _ => none) =
      Prod.fst <$> (simulateQ (signingWithCoins (keyedSignImpl schema.issuer gv x))
        ((fun z => (z.1, z.2.1, successfulRawHistory z.2.2)) <$> run)).run (fun _ => none) := by
    rw [simulateQ_map, StateT.run_map, Functor.map_map]
  have h' := congrArg (fun run => Prod.fst <$> (simulateQ (signingWithCoins (keyedSignImpl schema.issuer gv x)) run).run
      (fun _ => none)) he
  rw [← h, ← h] at h'
  have both := congrArg (fun r => (fun z => (⟨genVal g t, z.1.acc, z.1.out, z.2.2⟩ : RawPresentationView Raw F G Out)) <$> r) h'
  have hRun : rawAlgRun enc (annexAt pair bp2 W ao) env (guardedPresentationProver schema enc P) (W, inp W) gens =
      rawAlgRun enc (annexAt pair bp2 W ao) env
        (allowedAlgProver enc (fun v => allowed (encodeVector enc v)) P) (inp W) gens := by
    unfold rawAlgRun
    rfl
  rw [← hRun] at both
  simpa only [Functor.map_map, Function.comp_def, keepView, t, gv, gens, env, W, allowed] using both

variable [Fintype F] [∀ j, DecidableEq (Raw j)]

/-- The guarded typed presentation has the usual four named AGM reductions.
Explicit raw disclosure collisions are still measured in its actual issuance
history. This is the separated ideal signer experiment. -/
theorem guardedKeyedAnnexPresentationUnforgeability (q qs : Nat)
    (hg : g ≠ 0) (hbp2 : bp2 ≠ 0) (hwf : schema.WF n0) (hF : 2 ^ 66 ≤ Fintype.card F)
    (hpair : ∀ a : G, pair a bp2 = 0 → a = 0)
    (visible : ∀ o j a, publicValue o j = some a →
      (ao.stmtB o).disclosed.getD j.val none = some (enc j a))
    (hq : ∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun r => (r.value.data.encoded enc).isHash = true) q)
    (hqs : ∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun r => isIssueReq (r.value.data.encoded enc) = true) qs)
    (hnh : ∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun r => isH2cReq (r.value.data.encoded enc) = true) nh) :
    let S := encodeAlgProver enc (guardedPresentationProver schema enc P)
    let pub := fun W => (W, inp W)
    let trial := guardedKeyedPresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g
    Pr{let row ← trial}[RawPresentationWin ao wire enc publicValue schema row.generator row.accepted row.output row.history] ≤
      Pr{let b ← (fixedArityForgeExperiment schema.issuer n0 nh g bp2
        (presentationSignatureReduction pair bp2 n0 nh genLbl ao S pub))}[b = true] +
      Pr{let b ← presentationBasisDLExperiment pair bp2 schema n0 nh genLbl ao S pub g}[b = true] +
      Pr{let b ← (keyRecExperiment schema.issuer n0 nh g bp2
        (annexKeyRecReduction pair bp2 schema.issuer n0 nh genLbl ao S pub))}[b = true] +
      Pr{let b ← presentationMeaningDLExperiment pair bp2 schema n0 nh genLbl ao S pub g wire}[b = true] +
      ((q + k + 3 + qs * qs : Nat) : ℝ≥0∞) / Fintype.card F +
      Pr{let row ← trial}[(findDisclosedCollision enc publicValue row.history row.output).isSome] := by
  intro S pub trial
  let guarded : RawAlgProver F G (AnnexH F G CtxB CtxR) Lbl enc (G2 × Inp) Out :=
    guardedPresentationProver schema enc P
  let win := fun (row : RawPresentationView Raw F G Out) =>
    RawPresentationWin ao wire enc publicValue schema row.generator row.accepted row.output row.history
  let clash := fun (row : RawPresentationView Raw F G Out) => (findDisclosedCollision enc publicValue row.history row.output).isSome = true
  have proj := guardedKeyedPresentationTrial_view pair bp2 schema n0 nh genLbl ao enc P inp g
  have winLaw := congrArg (fun pc => Pr{let r ← pc}[win r]) proj
  have clashLaw := congrArg (fun pc => Pr{let r ← pc}[clash r]) proj
  have eqWin (r : RawPresentationView Raw F G Out) : win (keepView r) = win r := by
    simp only [win, keepView, RawPresentationWin, rawSignedVectors_successful]
  have eqClash (r : RawPresentationView Raw F G Out) : clash (keepView r) = clash r := by
    simp only [clash, keepView, findDisclosedCollision, rawSignedVectors_successful]
  simp only [prEvent_norm, eqWin] at winLaw
  simp only [prEvent_norm, eqClash] at clashLaw
  change Pr{let r ← trial}[win r] ≤ _ + Pr{let r ← trial}[clash r]
  rw [winLaw, clashLaw]
  exact keyedAnnexPresentationUnforgeability pair bp2 schema n0 nh genLbl ao wire enc publicValue guarded pub g
    q qs hg hbp2 hwf hF hpair visible
    (fun W gs => guardedPresentationProver_budget schema enc P inp W gs _ q (hq W gs))
    (fun W gs => guardedPresentationProver_budget schema enc P inp W gs _ qs (hqs W gs))
    (fun W gs => guardedPresentationProver_budget schema enc P inp W gs _ nh (hnh W gs))

end Agm.Bbs
