-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.PresentationArity

namespace Agm.Bbs

open OracleComp OracleSpec ENNReal

variable {F G G2 GT Lbl CtxB CtxR Out : Type} {L k : ℕ}
variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G2] [Module F G2]
variable [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT] [DecidableEq Lbl]
variable [DecidableEq CtxB] [DecidableEq CtxR] [SampleableType F]

/-- A valid BBS signature on a vector absent from the complete successful issuance history. -/
def FreshPresentationSignature (ip : IssuerParams F) (gv : ℕ → G) (x : F)
    (history : List (IssueAttempt F)) (result : Option (ForgeryCandidate F G)) : Prop :=
  ∃ c, result = some c ∧ c.messages.length = ip.iH.length ∧ c.A ≠ 0 ∧
    (x + c.e) • c.A = issuerB ip gv c.messages ∧ c.messages ∉ signedVectors history

variable (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
variable (schema : PresentationSchema F L) (n0 nh : ℕ) (genLbl : List Lbl)
variable (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
variable (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out)
variable (inp : G2 → Inp) (g : G)

local notation "candidate" => presentationSignature
local notation "honestRun" => loggedAnnexRun pair bp2 schema.issuer n0 nh genLbl ao P inp g

open Classical in
/-- For one key and generator draw, a fresh extracted signature in the original full-log run
is exactly a signature-challenger success of the named reduction. -/
theorem presentationSignature_point (x : F) (y : Fin (n0 + nh) → F) (hwf : schema.issuer.WF n0)
    (hadmit : ∀ (W : G2) (gens : List G),
      AllQueriesSatisfy (P.main ⟨inp W, fun _ => gens⟩) (fun q => admitsArity L q.value.data)) :
    Pr{let z ← honestRun x (fun i => y i • g)}[
      FreshPresentationSignature schema.issuer (genVal g fun i => y i • g) x z.2.2 (candidate z.1)] =
      Pr{let z ← (simulateQ
        (QueryImpl.ofLift unifSpec (StateT (List F → Option F) ProbComp) +
          fixedAritySignImpl schema.issuer (genVal g fun i : Fin n0 => y (Fin.castAdd nh i) • g) x)
        (presentationSignatureReduction pair bp2 n0 nh genLbl ao P inp g (fun i => y i • g)
          (x • bp2))).run (fun _ => none)}[
        FixedAritySignatureWin schema.issuer (genVal g fun i : Fin n0 => y (Fin.castAdd nh i) • g)
          x z.2 z.1] := by
  let A := annexAt pair bp2 (x • bp2) ao
  let t : Fin (n0 + nh) → G := fun i => y i • g
  let gv := genVal g fun i : Fin n0 => t (Fin.castAdd nh i)
  let gens := ((honestEnv (G := G) schema.issuer x n0 nh genLbl).gens g t).map Prod.fst
  let env := envH schema.issuer x n0 nh genLbl g t
  let rprog := algRunSt A (envS n0 nh genLbl t) P (inp (x • bp2)) gens
  let win : AlgResult A × (List F → Option F) → Prop := fun z =>
    FixedAritySignatureWin schema.issuer gv x z.2 (candidate z.1)
  have he := algRunSt_eraseIssuanceHistory env A _ rfl P (inp (x • bp2)) gens
  have hc := (annex_signCache_couple schema.issuer x n0 nh genLbl g t hwf A P (inp (x • bp2)) gens).prEvent_eq win
  have hadmit' : AllQueriesSatisfy rprog (admitsSignArity schema.issuer.iH.length) := by
    rw [schema.width]
    exact algRunSt_signing_admitted L A n0 nh genLbl t P (inp (x • bp2)) gens (hadmit _ _)
  have hl :
      Pr{let z ← honestRun x t}[
          FreshPresentationSignature schema.issuer (genVal g t) x z.2.2 (candidate z.1)] =
      Pr{let z ← honestRun x t}[win (z.1, z.2.1.1.eCache)] := by
    refine prEvent_congr_of_support _ _ _ (fun z hz => ?_)
    have hi := honest_issueHistory schema.issuer x n0 nh genLbl g t A P _ gens z hz
    unfold FreshPresentationSignature win FixedAritySignatureWin
    simp only [issuerB_gen schema.issuer n0 nh g t hwf, signedVectors_iff_cache hi, gv]
  rw [hl]
  have hl' : Pr{let z ← honestRun x t}[win (z.1, z.2.1.1.eCache)] =
      Pr{let z ← algRunSt A env P (inp (x • bp2)) gens}[win (z.1, z.2.1.eCache)] := by
    rw [← he]
    simp only [prEvent_norm]
    rfl
  rw [hl']
  simp only [prEvent_norm] at hc
  change _ = Pr{let z ← (simulateQ
    (QueryImpl.ofLift unifSpec (StateT (List F → Option F) ProbComp) +
      fixedAritySignImpl schema.issuer gv x)
    (presentationSignatureReduction pair bp2 n0 nh genLbl ao P inp g t (x • bp2))).run (fun _ => none)}[
      FixedAritySignatureWin schema.issuer gv x z.2 z.1]
  refine hc.trans ?_
  unfold presentationSignatureReduction
  rw [gens_eq n0 nh g t schema.issuer x genLbl]
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map, prEvent_norm]
  rw [simulateQ_fixedAritySignImpl_eq schema.issuer gv x rprog hadmit']

/-- A fresh BBS signature extracted in the full-log presentation game is bounded by the
success of the named chosen-message reduction. -/
theorem presentationSignature_bound (hwf : schema.issuer.WF n0)
    (hadmit : ∀ (W : G2) (gens : List G),
      AllQueriesSatisfy (P.main ⟨inp W, fun _ => gens⟩) (fun q => admitsArity L q.value.data)) :
    Pr{let x ← $ᵗ F; let y ← $ᵗ (Fin (n0 + nh) → F); let z ← honestRun x (fun i => y i • g)}[
        FreshPresentationSignature schema.issuer (genVal g fun i => y i • g) x z.2.2 (candidate z.1)] =
      Pr{let b ← (fixedArityForgeExperiment schema.issuer n0 nh g bp2
        (presentationSignatureReduction pair bp2 n0 nh genLbl ao P inp))}[b = true] := by
  simp only [fixedArityForgeExperiment, prEvent_norm, decide_eq_true_eq]
  refine prEvent_bind_congr_of_support _ _ _ fun x _ =>
    prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
  exact presentationSignature_point pair bp2 schema n0 nh genLbl ao P inp g x y hwf hadmit

end Agm.Bbs
