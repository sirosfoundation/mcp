-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.KeyedPresentation

/-! # Full-log presentation unforgeability with a keyed ideal scalar hash

The actual forgery experiment forwards typed issuance to a BBS signer whose
hash inputs contain the secret, ordered signed scalars and issuer domain.
The extraction game uses its cached-scalar acceptance rule. The abstract
field-valued hash, refusal checks in CoreSign and independent public queries
are distinguished in the accompanying theorems.
-/
namespace Agm.Bbs
open OracleComp OracleSpec ENNReal

variable {F G G2 GT Lbl CtxB CtxR Out : Type} {L k : ℕ} {Raw : Fin L → Type}
variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G2] [Module F G2]
variable [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT] [DecidableEq Lbl]
variable [DecidableEq CtxB] [DecidableEq CtxR] [SampleableType F]
variable (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
variable (schema : PresentationSchema F L) (n0 nh : ℕ) (genLbl : List Lbl)
variable (ao : AnnexOut F G CtxB CtxR Out k) (wire : Fin k → Out → ℕ) {Inp : Type}
variable (enc : (j : Fin L) → Raw j → F)
variable (publicValue : Out → (j : Fin L) → Option (Raw j))
variable (P : RawAlgProver F G (AnnexH F G CtxB CtxR) Lbl enc Inp Out)
variable (inp : G2 → Inp) (g : G)

noncomputable def keyedPresentationTrial : ProbComp (RawPresentationView Raw F G Out) := do
  let x ← $ᵗ F
  let y ← $ᵗ (Fin (n0 + nh) → F)
  let t := fun i => y i • g
  let gv := genVal g fun i : Fin n0 => t (Fin.castAdd nh i)
  let gens := ((honestEnv (G := G) schema.issuer x n0 nh genLbl).gens g t).map Prod.fst
  let run := rawAlgRun enc (annexAt pair bp2 (x • bp2) ao) (rejectWrongArity L (envS n0 nh genLbl t)) P (inp (x • bp2)) gens
  let ((r,_,log),_) ← (simulateQ (signingWithCoins (keyedSignImpl schema.issuer gv x)) run).run (fun _ => none)
  pure ⟨genVal g t, r.acc, r.out, log⟩

local notation "trial" => keyedPresentationTrial pair bp2 schema n0 nh genLbl ao enc P inp g

open Classical in
theorem keyedPresentationTrial_scalar (wf : schema.issuer.WF n0) :
    ((fun row => decide (PresentationWin schema row.generator ao wire row.accepted row.output
      (encodeAttempts enc row.history))) <$> trial) =ᵈ
      presentationUnforgeExp pair bp2 schema n0 nh genLbl ao wire (encodeAlgProver enc P) inp g := by
  rw [← rawPresentationTrial_scalar pair bp2 schema n0 nh genLbl ao wire enc P inp g]
  simp only [keyedPresentationTrial, rawPresentationTrial, map_bind, map_pure]
  apply EvalDistEq.bind_right
  intro x
  apply EvalDistEq.bind_right
  intro y
  let t := fun i : Fin (n0 + nh) => y i • g
  let A := annexAt pair bp2 (x • bp2) ao
  let gens := ((honestEnv (G := G) schema.issuer x n0 nh genLbl).gens g t).map Prod.fst
  let win (z : AlgResult A × List (IssueAttempt F)) := decide
    (PresentationWin schema (genVal g t) ao wire z.1.acc z.1.out z.2)
  have coupled := (rawKeyedPresentation_couple schema.issuer x n0 nh genLbl g t enc A P (inp (x • bp2)) gens wf).symm.map win
  simpa only [Functor.map_map, bind_pure_comp, Function.comp_def, win, t, A, gens] using coupled

variable [Fintype F] [∀ j, DecidableEq (Raw j)]

/-- The same four named AGM reductions and scalar loss as the signed-vector
theorem, plus the probability of finding an explicit encoder collision in
the actual raw issuance/disclosure history. -/
theorem keyedAnnexPresentationUnforgeability (q qs : ℕ)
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
    let S := encodeAlgProver enc P
    Pr{let row ← trial}[RawPresentationWin ao wire enc publicValue schema row.generator
        row.accepted row.output row.history] ≤
      Pr{let b ← (fixedArityForgeExperiment schema.issuer n0 nh g bp2
        (presentationSignatureReduction pair bp2 n0 nh genLbl ao S inp))}[b = true] +
      Pr{let b ← (presentationBasisDLExperiment pair bp2 schema n0 nh genLbl ao S inp g)}[b = true] +
      Pr{let b ← (keyRecExperiment schema.issuer n0 nh g bp2
        (annexKeyRecReduction pair bp2 schema.issuer n0 nh genLbl ao S inp))}[b = true] +
      Pr{let b ← (presentationMeaningDLExperiment pair bp2 schema n0 nh genLbl ao S inp g wire)}[b = true] +
      ((q + k + 3 + qs * qs : ℕ) : ℝ≥0∞) / Fintype.card F +
      Pr{let row ← trial}[(findDisclosedCollision enc publicValue row.history row.output).isSome] := by
  classical
  intro S
  have split := rawPresentation_loss ao wire enc publicValue trial schema
    RawPresentationView.generator RawPresentationView.accepted RawPresentationView.output RawPresentationView.history
    (fun row _ => visible row.output)
  have scalar := annexPresentationUnforgeability pair bp2 schema n0 nh genLbl ao wire S inp g
    q qs hg hbp2 hwf hF hpair
    (fun W gs => encodedClient_admitsArity enc (P.main ⟨inp W, fun _ => gs⟩))
    (fun W gs => encodedClient_budget enc _ _ q (hq W gs))
    (fun W gs => encodedClient_budget enc _ _ qs (hqs W gs))
    (fun W gs => encodedClient_budget enc _ _ nh (hnh W gs))
  have eq := (keyedPresentationTrial_scalar pair bp2 schema n0 nh genLbl ao wire enc P inp g hwf.1).prEvent_eq (· = true)
  simp only [prEvent_norm, decide_eq_true_eq] at eq
  exact split.trans (add_le_add (eq.le.trans scalar) le_rfl)

end Agm.Bbs
