-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.PresentationReductionBounds

namespace Agm.Bbs

open OracleComp OracleSpec ENNReal

private theorem prEvent_or5_le {α : Type} (pc : ProbComp α) (a b c d e : α → Prop) :
    Pr{let z ← pc}[a z ∨ b z ∨ c z ∨ d z ∨ e z] ≤
      Pr{let z ← pc}[a z] + Pr{let z ← pc}[b z] + Pr{let z ← pc}[c z] +
        Pr{let z ← pc}[d z] + Pr{let z ← pc}[e z] := by
  have hde := prEvent_or_le pc d e
  have hcde := (prEvent_or_le pc c (fun z => d z ∨ e z)).trans (add_le_add le_rfl hde)
  have hbcde := (prEvent_or_le pc b (fun z => c z ∨ d z ∨ e z)).trans (add_le_add le_rfl hcde)
  have habcde := (prEvent_or_le pc a (fun z => b z ∨ c z ∨ d z ∨ e z)).trans (add_le_add le_rfl hbcde)
  exact habcde.trans_eq (by ac_rfl)

private theorem prEvent_bind_le_const' {α : Type} (pc : ProbComp α) (next : α → ProbComp Prop)
    (c : ℝ≥0∞) (h : ∀ a, prEvent (next a) ≤ c) : prEvent (pc >>= next) ≤ c := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_lintegral']
  calc _ ≤ ∫⁻ _, c ∂evalDist pc := MeasureTheory.lintegral_mono h
    _ = c * evalDist pc Set.univ := MeasureTheory.lintegral_const _
    _ ≤ c := mul_le_of_le_one_right' (evalDist_apply_univ_le_one pc)

variable {F G G2 GT Lbl CtxB CtxR Out : Type} {L k : ℕ}
variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G2] [Module F G2]
variable [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT] [DecidableEq Lbl]
variable [DecidableEq CtxB] [DecidableEq CtxR] [SampleableType F] [Fintype F]

variable (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
variable (schema : PresentationSchema F L) (n0 nh : ℕ) (genLbl : List Lbl)
variable (ao : AnnexOut F G CtxB CtxR Out k) (wire : Fin k → Out → ℕ) {Inp : Type}
variable (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out)
variable (inp : G2 → Inp) (g : G)

local notation "A[" x "]" => annexAt pair bp2 (x • bp2) ao
local notation "World" =>
  (Σ x : F, (Fin (n0 + nh) → F) × (AlgResult (A[x]) × LoggedAnnexState F Lbl n0 nh))

/-- AGM+ROM presentation unforgeability for one issuer/schema with chosen width `L`, one
BBS proof and `k` linked range proofs. Issuance remains available throughout the original
prover's run. A win is unsupported by every successfully issued vector. The four success
probabilities on the right are for the named reductions in their own experiments. -/
theorem annexPresentationUnforgeability (q qs : ℕ)
    (hg : g ≠ 0) (hbp2 : bp2 ≠ 0) (hwf : schema.WF n0) (hF : 2 ^ 66 ≤ Fintype.card F)
    (hpair : ∀ a : G, pair a bp2 = 0 → a = 0)
    (hadmit : ∀ (W : G2) (gens : List G),
      AllQueriesSatisfy (P.main ⟨inp W, fun _ => gens⟩) (fun q => admitsArity L q.value.data))
    (hq : ∀ (W : G2) (gens : List G),
      IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩) (fun q => q.value.data.isHash = true) q)
    (hqs : ∀ (W : G2) (gens : List G),
      IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩) (fun q => isIssueReq q.value.data = true) qs)
    (hnh : ∀ (W : G2) (gens : List G),
      IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩) (fun q => isH2cReq q.value.data = true) nh) :
    Pr{let b ← (presentationUnforgeExp pair bp2 schema n0 nh genLbl ao wire P inp g)}[b = true] ≤
      Pr{let b ← (fixedArityForgeExperiment schema.issuer n0 nh g bp2
        (presentationSignatureReduction pair bp2 n0 nh genLbl ao P inp))}[b = true] +
      Pr{let b ← (presentationBasisDLExperiment pair bp2 schema n0 nh genLbl ao P inp g)}[b = true] +
      Pr{let b ← (keyRecExperiment schema.issuer n0 nh g bp2
        (annexKeyRecReduction pair bp2 schema.issuer n0 nh genLbl ao P inp))}[b = true] +
      Pr{let b ← (presentationMeaningDLExperiment pair bp2 schema n0 nh genLbl ao P inp g wire)}[
        b = true] + ((q + k + 3 + qs * qs : ℕ) : ℝ≥0∞) / Fintype.card F := by
  let pc := annexIssuanceGame pair bp2 schema.issuer n0 nh genLbl ao P inp g
  let win : World → Prop := fun z =>
    PresentationWin schema (genVal g fun i => z.2.1 i • g) ao wire z.2.2.1.acc z.2.2.1.out z.2.2.2.2
  let sig : World → Prop := fun z =>
    FreshPresentationSignature schema.issuer (genVal g fun i => z.2.1 i • g) z.1 z.2.2.2.2
      (presentationSignature z.2.2.1)
  let basis : World → Prop := fun z =>
    ∃ v, relOf (A[z.1]) z.2.2.1 = some v ∧ translate v z.2.2.2.1.2 ≠ 0
  let key : World → Prop := fun z =>
    (∃ v, relOf (A[z.1]) z.2.2.1 = some v ∧ translate v z.2.2.2.1.2 = 0) ∨
      bbsE z.2.2.1 = some (-z.1)
  let meaning : World → Prop := fun z =>
    ∃ row ∈ presentationMeaningRows schema wire z.2.2.1 (n0 + nh),
      row ≠ 0 ∧ rowEval row g (fun i => z.2.1 i • g) = 0
  let bad : World → Prop := fun z =>
    z.2.2.1.acc = true ∧ ¬ (AllWitnesses (A[z.1]) z.2.2.1 ∨ HasRelation (A[z.1]) z.2.2.1)
  have hcover := (prEvent_mono_of_support pc win (fun z =>
      sig z ∨ basis z ∨ key z ∨ meaning z ∨ bad z) (fun z hz hwin => by
    simp only [pc, annexIssuanceGame] at hz
    obtain ⟨x, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨run, hrun, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact presentationWin_cases pair bp2 schema n0 nh genLbl ao P inp g wire x
      (fun i => y i • g) hwf hpair run hrun hwin)).trans (prEvent_or5_le pc sig basis key meaning bad)
  have hwin :
      Pr{let b ← (presentationUnforgeExp pair bp2 schema n0 nh genLbl ao wire P inp g)}[b = true] =
        Pr{let z ← pc}[win z] := by
    simpa only [pc, win, annexIssuanceGame, prEvent_norm] using
      presentationUnforgeExp_eq pair bp2 schema n0 nh genLbl ao P inp g wire hadmit
  have hsig :
      Pr{let z ← pc}[sig z] ≤ Pr{let b ← (fixedArityForgeExperiment schema.issuer n0 nh g bp2
        (presentationSignatureReduction pair bp2 n0 nh genLbl ao P inp))}[b = true] := by
    simpa only [pc, sig, annexIssuanceGame, prEvent_norm] using
      (presentationSignature_bound pair bp2 schema n0 nh genLbl ao P inp g hwf.1 hadmit).le
  have hbasis := presentationBasisDL_bound pair bp2 schema n0 nh genLbl ao P inp g hg
  have hkey := presentationKeyRec_bound pair bp2 schema n0 nh genLbl ao P inp g hg hbp2 hwf.1 qs hqs hnh
  have hmeaning := presentationMeaningDL_bound pair bp2 schema n0 nh genLbl ao P inp g wire hg
  have hbad : Pr{let z ← pc}[bad z] ≤ ((q + k + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
    simp only [pc, bad, annexIssuanceGame, prEvent_norm]
    refine prEvent_bind_le_const' ($ᵗ F) _ _ fun x =>
      prEvent_bind_le_const' ($ᵗ (Fin (n0 + nh) → F)) _ _ fun y => ?_
    exact loggedPresentation_loss pair bp2 schema n0 nh genLbl ao P inp g q hF hq x (fun i => y i • g)
  rw [hwin]
  refine hcover.trans ((add_le_add (add_le_add (add_le_add (add_le_add hsig hbasis) hkey) hmeaning) hbad).trans_eq ?_)
  push_cast
  simp only [div_eq_mul_inv, one_mul]
  ring

end Agm.Bbs
