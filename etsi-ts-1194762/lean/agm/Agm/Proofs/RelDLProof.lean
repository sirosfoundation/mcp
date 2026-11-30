-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.Track
import Agm.Proofs.AffDL
import Agm.Bbs.Reductions

/-!
# P5.4 R1: a relation with a nonzero translation gives DL (`relDL`, `annexRelDL`)

- `rowEval_translate`: the translation's value is the relation's combination of the rows' values;
- `relOf_isRelation`: `relOf` returns explicit relations;
- `relDL`: on the event, `relFinder`'s output is a nonzero affine relation over `(g, t)` (the
  received elements are the rows' values, `track_algRunSt`), so the event is inside the affine
  experiment, and `affExperiment_le` bounds that by DL plus `1/N`;
- `annexRelDL`: `relDL` for the annex game.
-/

namespace Agm

open OracleComp OracleSpec GroupModel.Interaction
open scoped ENNReal

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

section translate
variable {ι : Type} [Fintype ι]

theorem evaluate_nil_left (B : List G) : evaluate ([] : List F) B = 0 := by
  rw [evaluate_eq_evalV]
  convert evalV_zero (F := F) B
  funext k
  simp [vecOf]

theorem evaluate_nil_right (v : List F) : evaluate v ([] : List G) = 0 := by
  simp [evaluate]

theorem evaluate_cons (a : F) (v : List F) (b : G) (B : List G) :
    evaluate (a :: v) (b :: B) = a • b + evaluate v B := by
  rw [evaluate_eq_evalV, evaluate_eq_evalV, evalV_cons]
  rfl

/-- The translation's value is the relation's combination of the rows' values. -/
theorem rowEval_translate (v : List F) (rows : List (Option ι → F)) (g : G) (t : ι → G) :
    rowEval (translate v rows) g t = evaluate v (rows.map fun ρ => rowEval ρ g t) := by
  induction rows generalizing v with
  | nil =>
      rw [List.map_nil, evaluate_nil_right]
      have h0 : translate v ([] : List (Option ι → F)) = 0 := by funext i; simp [translate]
      rw [h0]
      simp [rowEval]
  | cons ρ rows ih =>
      cases v with
      | nil =>
          have h0 : translate ([] : List F) (ρ :: rows) = 0 := by funext i; simp [translate]
          rw [h0, evaluate_nil_left]
          simp [rowEval]
      | cons a v =>
          have hc : translate (a :: v) (ρ :: rows) = a • ρ + translate v rows := by
            funext i
            simp [translate]
          rw [hc, List.map_cons, evaluate_cons, ← ih v]
          show Bbs.rowEvalLin g t (a • ρ + translate v rows) = _
          rw [map_add, map_smul]
          rfl

end translate

variable [SampleableType F] [DecidableEq F] [DecidableEq G]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type} [DecidableEq H]

omit [SampleableType F] [DecidableEq H] in
/-- `relOf` returns explicit relations. -/
theorem relOf_isRelation (A : AlgStarSetting F G m Stmt Proof Commit H Out) (r : AlgResult A)
    (v : List F) (h : relOf A r = some v) : IsRelation r.basis v := by
  unfold relOf at h
  obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some h
  split at hi
  · split_ifs at hi with hr
    cases hi
    exact hr
  · cases hi

variable [Fintype F] {E ι : Type} {ER : E → Type} [Fintype ι]

/-- **R1** (`relDLStatement`). -/
theorem relDL [FinEnum ι] (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (X : ExplEnv F G E ι ER) {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp) (g : G) :
    relDLStatement A X P inp g := by
  intro hX hg
  refine le_trans ?_ (affExperiment_le g hg (relFinder A X P inp))
  simp only [affExperiment, relFinder, prEvent_norm]
  apply prEvent_bind_mono_of_support
  intro x _
  refine prEvent_mono_of_support _ _ _ fun z hz hE => ?_
  obtain ⟨v, hv, hne⟩ := hE
  simp only [hv, decide_eq_true_eq]
  refine ⟨hne, ?_⟩
  have hrun : z.1.basis = z.2.map fun ρ => rowEval ρ g (fun i => x i • g) := by
    simp only [relRun] at hz
    obtain ⟨z', hz', hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact track_algRunSt A X hX g _ P inp z' hz'
  have he := rowEval_translate v z.2 g (fun i => x i • g)
  rw [← hrun] at he
  exact he.trans (relOf_isRelation A z.1 v hv).2.2

end Agm

namespace Agm.Bbs

open OracleComp OracleSpec

variable {F G G2 GT Lbl CtxB CtxR Out : Type} {k : ℕ}
variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G2] [Module F G2]
variable [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT] [DecidableEq Lbl]
variable [DecidableEq CtxB] [DecidableEq CtxR] [SampleableType F] [Fintype F]

/-- **R1 for the annex game** (`annexRelDLStatement`). -/
theorem annexRelDL (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2) (ip : IssuerParams F) (n0 nh : ℕ)
    (genLbl : List Lbl) (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out) (inp : G2 → Inp)
    (g : G) (x : F) : annexRelDLStatement pair bp2 ip n0 nh genLbl ao P inp g x :=
  relDL _ _ _ _ _

end Agm.Bbs
