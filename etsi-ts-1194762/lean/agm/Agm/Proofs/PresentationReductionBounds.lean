-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.PresentationGame

namespace Agm.Bbs

open OracleComp OracleSpec ENNReal Star

variable {F G G2 GT Lbl CtxB CtxR Out : Type} {L k : ℕ}
variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G2] [Module F G2]
variable [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT] [DecidableEq Lbl]
variable [DecidableEq CtxB] [DecidableEq CtxR] [SampleableType F] [Fintype F]

variable (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
variable (schema : PresentationSchema F L) (n0 nh : ℕ) (genLbl : List Lbl)
variable (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
variable (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out)
variable (inp : G2 → Inp) (g : G)

local notation "A[" x "]" => annexAt pair bp2 (x • bp2) ao
local notation "loggedGame" => annexIssuanceGame pair bp2 schema.issuer n0 nh genLbl ao P inp g

/-- The original basis-relation reduction R1, averaged over the issuer key. -/
noncomputable def presentationBasisDLExperiment : ProbComp Bool := do
  let x ← $ᵗ F
  DiffieHellman.dlogExperiment g (affReduction
    (relFinder (A[x]) (honestEnv schema.issuer x n0 nh genLbl) P (inp (x • bp2))))

/-- The affine DL reduction on checked message-commitment and Pedersen-opening relations. -/
noncomputable def presentationMeaningDLExperiment (wire : Fin k → Out → ℕ) : ProbComp Bool := do
  let x ← $ᵗ F
  DiffieHellman.dlogExperiment g (affReduction
    (presentationMeaningRelFinder pair bp2 schema n0 nh genLbl ao wire P inp x))

omit [Fintype F] in
/-- Erasing the audit state preserves probabilities of events depending on the AGM output and
its relation rows. -/
theorem loggedGame_relEvent
    (p : (x : F) → AlgResult (A[x]) × List (Option (Fin (n0 + nh)) → F) → Prop) :
    Pr{let z ← loggedGame}[p z.1 (z.2.2.1, z.2.2.2.1.2)] =
    Pr{let x ← $ᵗ F; let y ← $ᵗ (Fin (n0 + nh) → F);
       let z ← (relRun (A[x]) (honestEnv schema.issuer x n0 nh genLbl)
        P (inp (x • bp2)) g (fun i => y i • g))}[p x z] := by
  simp only [annexIssuanceGame, prEvent_norm]
  refine prEvent_bind_congr_of_support _ _ _ fun x _ =>
    prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
  rw [← loggedAnnexRun_erase pair bp2 schema.issuer n0 nh genLbl ao P inp g x (fun i => y i • g)]
  simp only [prEvent_norm]

/-- Nonzero translations of original extracted basis relations use the existing R1 experiment. -/
theorem presentationBasisDL_bound (hg : g ≠ 0) :
    Pr{let z ← loggedGame}[
      ∃ v, relOf (A[z.1]) z.2.2.1 = some v ∧ translate v z.2.2.2.1.2 ≠ 0] ≤
      Pr{let b ← (presentationBasisDLExperiment pair bp2 schema n0 nh genLbl ao P inp g)}[b = true] +
        1 / Fintype.card F := by
  have he := loggedGame_relEvent pair bp2 schema n0 nh genLbl ao P inp g
    (fun x z => ∃ v, relOf (A[x]) z.1 = some v ∧ translate v z.2 ≠ 0)
  rw [he]
  simp only [presentationBasisDLExperiment, prEvent_norm]
  refine prEvent_bind_le_add_const _ _ _ _ fun x => ?_
  have hR1 := annexRelDL pair bp2 schema.issuer n0 nh genLbl ao P inp g x
    (honestEnvFaithful schema.issuer x n0 nh genLbl) hg
  rw [← prEvent_sample_congr instSampleableTypeFinFunc] at hR1
  exact hR1

/-- Zero translations and the BBS key candidate use the original R2 experiment. -/
theorem presentationKeyRec_bound (hg : g ≠ 0) (hbp2 : bp2 ≠ 0) (hwf : schema.issuer.WF n0) (qs : ℕ)
    (hqs : ∀ (W : G2) (gens : List G),
      IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩) (fun q => isIssueReq q.value.data = true) qs)
    (hnh : ∀ (W : G2) (gens : List G),
      IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩) (fun q => isH2cReq q.value.data = true) nh) :
    Pr{let z ← loggedGame}[
      (∃ v, relOf (A[z.1]) z.2.2.1 = some v ∧ translate v z.2.2.2.1.2 = 0) ∨
        bbsE z.2.2.1 = some (-z.1)] ≤
      Pr{let b ← (keyRecExperiment schema.issuer n0 nh g bp2
        (annexKeyRecReduction pair bp2 schema.issuer n0 nh genLbl ao P inp))}[b = true] +
        ((qs * qs : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have he := loggedGame_relEvent pair bp2 schema n0 nh genLbl ao P inp g
    (fun x z => (∃ v, relOf (A[x]) z.1 = some v ∧ translate v z.2 = 0) ∨ bbsE z.1 = some (-x))
  rw [he]
  exact annexKeyRec pair bp2 schema.issuer n0 nh genLbl ao P inp g qs hg hbp2 hwf hqs hnh

omit [SampleableType F] [Fintype F] in
/-- The named meaning relation finder returns a nonzero row evaluating to zero whenever
one of its computed candidates passes the check. -/
theorem validatedMeaningRow_spec {n : ℕ} (t : Fin n → G) (rows : List (Option (Fin n) → F))
    (h : ∃ a ∈ rows, a ≠ 0 ∧ rowEval a g t = 0) :
    ((validatedMeaningRow g t rows).getD 0) ≠ 0 ∧ rowEval ((validatedMeaningRow g t rows).getD 0) g t = 0 := by
  unfold validatedMeaningRow
  simp only [h, dite_true]
  exact (Classical.choose_spec h).2

/-- The explicit relations from zero BBS commitments or unequal range openings yield the
second named DL experiment, with the affine-programming loss of one inverse field size. -/
theorem presentationMeaningDL_bound (wire : Fin k → Out → ℕ) (hg : g ≠ 0) :
    Pr{let z ← loggedGame}[
      ∃ row ∈ presentationMeaningRows schema wire z.2.2.1 (n0 + nh),
        row ≠ 0 ∧ rowEval row g (fun i => z.2.1 i • g) = 0] ≤
      Pr{let b ← (presentationMeaningDLExperiment pair bp2 schema n0 nh genLbl ao P inp g wire)}[
        b = true] + 1 / Fintype.card F := by
  simp only [annexIssuanceGame, presentationMeaningDLExperiment, prEvent_norm]
  refine prEvent_bind_le_add_const _ _ _ _ fun x => ?_
  let finder := presentationMeaningRelFinder pair bp2 schema n0 nh genLbl ao wire P inp x
  have ha := affExperiment_le g hg finder
  unfold affExperiment at ha
  simp only [prEvent_norm, decide_eq_true_eq] at ha
  rw [← prEvent_sample_congr instSampleableTypeFinFunc] at ha
  refine le_trans ?_ ha
  simp only [finder, presentationMeaningRelFinder, prEvent_norm]
  refine prEvent_bind_mono_of_support _ _ _ fun y _ => ?_
  exact prEvent_mono_of_support _ _ _ fun z _ hz =>
    validatedMeaningRow_spec g (fun i => y i • g) _ hz

end Agm.Bbs
