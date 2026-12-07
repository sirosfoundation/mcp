-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.PresentationMeaning
import Agm.Proofs.PresentationSignatureBound
import Agm.Proofs.Concrete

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
local notation "honestRun" => loggedAnnexRun pair bp2 schema.issuer n0 nh genLbl ao P inp g

omit [Fintype F] in
/-- Each winning run yields an actual fresh signature, an original basis relation, a key
candidate, a message/commitment relation, or the straight-line extractor's bad event. -/
theorem presentationWin_cases (wire : Fin k → Out → ℕ) (x : F) (t : Fin (n0 + nh) → G)
    (hwf : schema.WF n0) (hpair : ∀ a : G, pair a bp2 = 0 → a = 0)
    (z : AlgResult (A[x]) × LoggedAnnexState F Lbl n0 nh) (hz : z ∈ support (honestRun x t))
    (hwin : PresentationWin schema (genVal g t) ao wire z.1.acc z.1.out z.2.2) :
    FreshPresentationSignature schema.issuer (genVal g t) x z.2.2 (presentationSignature z.1) ∨
    (∃ v, relOf (A[x]) z.1 = some v ∧ translate v z.2.1.2 ≠ 0) ∨
    ((∃ v, relOf (A[x]) z.1 = some v ∧ translate v z.2.1.2 = 0) ∨ bbsE z.1 = some (-x)) ∨
    (∃ row ∈ presentationMeaningRows schema wire z.1 (n0 + nh), row ≠ 0 ∧ rowEval row g t = 0) ∨
    (z.1.acc = true ∧ ¬ (AllWitnesses (A[x]) z.1 ∨ HasRelation (A[x]) z.1)) := by
  let env := withIssuanceHistory (envH schema.issuer x n0 nh genLbl g t)
  let gens := ((honestEnv (G := G) schema.issuer x n0 nh genLbl).gens g t).map Prod.fst
  have hz' : z.1 ∈ support (algRun (A[x]) env P (inp (x • bp2)) gens) := by
    simp only [algRun, support_map, Set.mem_image]
    exact ⟨z, hz, rfl⟩
  have hchecks := (algRun_acc (A[x]) env P (inp (x • bp2)) gens z.1 hz' hwin.1).2
  by_cases hwit : AllWitnesses (A[x]) z.1
  · rcases presentationMeaning pair bp2 schema ao wire g x t hwf hpair z.1
        hchecks hwit hwin.2.1 hwin.2.2.1 with hsig | hkey | hrel
    · obtain ⟨c, hc, hlen, ha, heq, hsat⟩ := hsig
      exact Or.inl ⟨c, hc, hlen.trans schema.width.symm, ha, heq,
        fun hm => hwin.2.2.2 ⟨c.messages, hm, hsat⟩⟩
    · exact Or.inr (Or.inr (Or.inl (Or.inr hkey)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hrel)))
  · by_cases hrel : HasRelation (A[x]) z.1
    · obtain ⟨v, hv⟩ := hrel
      by_cases hzero : translate v z.2.1.2 = 0
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨v, hv, hzero⟩)))
      · exact Or.inr (Or.inl ⟨v, hv, hzero⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hwin.1, not_or.mpr ⟨hwit, hrel⟩⟩)))

/-- The probability of the AGM extractor's bad event in the logged experiment. -/
theorem loggedPresentation_loss (q : ℕ) (hF : 2 ^ 66 ≤ Fintype.card F)
    (hq : ∀ (W : G2) (gens : List G),
      IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩) (fun q => q.value.data.isHash = true) q)
    (x : F) (t : Fin (n0 + nh) → G) :
    Pr{let z ← honestRun x t}[z.1.acc = true ∧ ¬ (AllWitnesses (A[x]) z.1 ∨ HasRelation (A[x]) z.1)] ≤
      ((q + k + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  let env := withIssuanceHistory (envH schema.issuer x n0 nh genLbl g t)
  let gens := ((honestEnv (G := G) schema.issuer x n0 nh genLbl).gens g t).map Prod.fst
  let pd : PairingData F G G2 GT := ⟨pair, bp2, x • bp2⟩
  let data := annexData pd ao.stmtB ao.proofB ao.stmtR ao.proofR ao.ok
  have hB := Bbs.instSound (Ctx := CtxB) pd hF
  have hR := Range.instSound (F := F) (G := G) (Ctx := CtxR)
  have hsound := annexInst_sound data _ _ hB hR
  have hbad := annexBadBound data _ _ hB.1 hR.1
  have hl := algRun_loss (A[x]) env P (inp (x • bp2)) gens q (fun i => (hsound i).2.1)
    hbad (hq _ _)
  simp only [algRun, prEvent_norm] at hl
  refine hl.trans (le_of_eq ?_)
  rw [show ((A[x]).ell : ℝ≥0∞) = 1 from rfl, mul_one_div, ← ENNReal.add_div]
  congr 1
  push_cast
  ring

omit [Fintype F] in
/-- The fixed-width guarded game and original logged game have equal winning probabilities
for the original prover on admitted requests. -/
theorem presentationUnforgeExp_eq (wire : Fin k → Out → ℕ)
    (hadmit : ∀ (W : G2) (gens : List G),
      AllQueriesSatisfy (P.main ⟨inp W, fun _ => gens⟩) (fun q => admitsArity L q.value.data)) :
    Pr{let b ← presentationUnforgeExp pair bp2 schema n0 nh genLbl ao wire P inp g}[b = true] =
    Pr{let x ← $ᵗ F; let y ← $ᵗ (Fin (n0 + nh) → F); let z ← honestRun x (fun i => y i • g)}[
      PresentationWin schema (genVal g fun i => y i • g) ao wire z.1.acc z.1.out z.2.2] := by
  simp only [presentationUnforgeExp, prEvent_norm, decide_eq_true_eq]
  refine prEvent_bind_congr_of_support _ _ _ fun x _ =>
    prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
  unfold fixedArityAnnexRun loggedAnnexRun
  simp only
  rw [algRunSt_rejectWrongArity_eq _ _ _ _ _ _ (hadmit _ _)]

end Agm.Bbs
