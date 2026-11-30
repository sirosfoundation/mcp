-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.R2Step
import Agm.Proofs.R2Coll
import Agm.Proofs.R2Coord
import Agm.Proofs.RelDLProof
import Agm.Proofs.BindBound

/-!
# P5.16 R2: issued-signature relations and `x = −e` give key recovery (`annexKeyRec`)

- `gens_eq`, `track_run_eq`, `sign_run_eq'`: the frozen environments' runs are those of the
  transparent copies;
- `keyRec_point` (for each key `x` and challenge vector `y`): the honest run's event is at most
  the reduction's success plus `q_s²/N`. On the honest support, with distinct issued `e`, a
  relation whose translation vanishes has `x` among the roots of `keyPoly` (`keyrec_alg`, with
  `HInv`, `algRunSt_slot` and R1's tracked rows), and `bbsE = −x` gives the candidate `x`; the
  coupling (`annex_couple`) carries the candidates to the reduction's run, whose choice is then
  `x` (`BP2 ≠ 0`); colliding `e` cost `q_s²/N` (`algRunSt_coll`);
- `annexKeyRec`: `annexKeyRecStatement` (swap the draws of `x` and `y`, integrate).
-/

namespace Agm.Bbs
open OracleComp OracleSpec Star ENNReal Polynomial

variable {F G G2 GT Lbl CtxB CtxR Out : Type} {k : ℕ}
variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G2] [Module F G2]
variable [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT] [DecidableEq Lbl]
variable [DecidableEq CtxB] [DecidableEq CtxR] [SampleableType F] [Fintype F]

omit [DecidableEq G] [Fintype F] in
theorem gens_eq (n0 nh : ℕ) (g : G) (t : Fin (n0 + nh) → G) (ip : IssuerParams F) (x : F)
    (genLbl : List Lbl) :
    (g :: List.ofFn fun i : Fin n0 => t (Fin.castAdd nh i)) =
      ((honestEnv (G := G) ip x n0 nh genLbl).gens g t).map Prod.fst := by
  simp only [honestEnv, List.map_cons, List.map_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_ofFn] at h1
  simp [tAt, show i < n0 + nh by omega, Fin.castAdd]

omit [DecidableEq GT] [DecidableEq CtxB] [DecidableEq CtxR] [Fintype F] in
theorem track_run_eq (ip : IssuerParams F) (x : F) (n0 nh : ℕ) (genLbl : List Lbl) (g : G)
    (t : Fin (n0 + nh) → G) {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type}
    [DecidableEq H] (A : AlgStarSetting F G m Stmt Proof Commit H Out) {Inp : Type}
    (P : AlgProver F G H (EReq F Lbl) ERep Inp Out) (inp : Inp) (gens : List G) :
    (fun z => (z.1, (fun σ => σ : ((honestEnv (G := G) ip x n0 nh genLbl).track g t).σ →
        (envH ip x n0 nh genLbl g t).σ) z.2)) <$>
      algRunSt A ((honestEnv ip x n0 nh genLbl).track g t) P inp gens =
    algRunSt A (envH ip x n0 nh genLbl g t) P inp gens := by
  refine algRunSt_map A ((honestEnv ip x n0 nh genLbl).track g t) (envH ip x n0 nh genLbl g t)
    _ _ rfl rfl (fun σ => σ) rfl (fun r σ => ?_) P inp gens
  show (fun p => p) <$> (((honestEnv ip x n0 nh genLbl).track g t).step r).run σ = _
  rw [id_map']
  cases r <;> rfl

omit [Fintype F] in
theorem sign_run_eq (n0 nh : ℕ) (genLbl : List Lbl) (t : Fin (n0 + nh) → G) {m : ℕ}
    {Stmt Proof Commit : Fin m → Type} {H Out : Type} [DecidableEq H]
    (A : AlgStarSetting F G m Stmt Proof Commit H Out) {Inp : Type}
    (P : AlgProver F G H (EReq F Lbl) ERep Inp Out) (inp : Inp) (gens : List G) :
    (fun z => (z.1, (fun σ => σ : (signEnv (F := F) n0 nh genLbl t).σ →
        (envS (F := F) (G := G) n0 nh genLbl t).σ) z.2)) <$>
      algRunSt A (signEnv n0 nh genLbl t) P inp gens =
    algRunSt A (envS n0 nh genLbl t) P inp gens := by
  refine algRunSt_map A (signEnv n0 nh genLbl t) (envS n0 nh genLbl t) _ _ rfl rfl (fun σ => σ) rfl
    (fun r σ => ?_) P inp gens
  show (fun p => p) <$> ((signEnv n0 nh genLbl t).step r).run σ = _
  rw [id_map']
  cases r <;> rfl

omit [Fintype F] in
theorem sign_run_eq' (n0 nh : ℕ) (genLbl : List Lbl) (t : Fin (n0 + nh) → G) {m : ℕ}
    {Stmt Proof Commit : Fin m → Type} {H Out : Type} [DecidableEq H]
    (A : AlgStarSetting F G m Stmt Proof Commit H Out) {Inp : Type}
    (P : AlgProver F G H (EReq F Lbl) ERep Inp Out) (inp : Inp) (gens : List G) :
    algRunSt A (signEnv n0 nh genLbl t) P inp gens = algRunSt A (envS n0 nh genLbl t) P inp gens :=
  (id_map (algRunSt A (signEnv n0 nh genLbl t) P inp gens)).symm.trans
    (sign_run_eq n0 nh genLbl t A P inp gens)

/-- **R2 for one key and one challenge vector.** -/
theorem keyRec_point (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2) (ip : IssuerParams F) (n0 nh : ℕ)
    (genLbl : List Lbl) (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out) (inp : G2 → Inp)
    (g : G) (qs : ℕ) (x : F) (y : Fin (n0 + nh) → F) (hbp2 : bp2 ≠ 0) (hwf : ip.WF n0)
    (hqs : ∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun x => isIssueReq x.value.data = true) qs)
    (hnh : ∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun x => isH2cReq x.value.data = true) nh) :
    Pr{let z ← relRun (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
        (inp (x • bp2)) g (fun i => y i • g)}[
        (∃ v, relOf _ z.1 = some v ∧ translate v z.2 = 0) ∨ bbsE z.1 = some (-x)] ≤
      Pr{let x' ← (simulateQ (QueryImpl.ofLift unifSpec (StateT (List F → Option F) ProbComp) +
          signImpl ip (genVal g fun i : Fin n0 => y (Fin.castAdd nh i) • g) x)
          (annexKeyRecReduction pair bp2 ip n0 nh genLbl ao P inp g (fun i => y i • g)
            (x • bp2))).run' (fun _ => none)}[x' = x] +
        ((qs * qs : ℕ) : ℝ≥0∞) / Fintype.card F := by
  set A := annexAt pair bp2 (x • bp2) ao with hA
  set t : Fin (n0 + nh) → G := fun i => y i • g with ht
  set gensL := ((honestEnv (G := G) ip x n0 nh genLbl).gens g t).map Prod.fst with hgL
  -- the honest run as the transparent copy
  have hL : Pr{let z ← relRun A (honestEnv ip x n0 nh genLbl) P (inp (x • bp2)) g t}[
        (∃ v, relOf _ z.1 = some v ∧ translate v z.2 = 0) ∨ bbsE z.1 = some (-x)] =
      Pr{let z ← algRunSt A (envH ip x n0 nh genLbl g t) P (inp (x • bp2)) gensL}[
        (∃ v, relOf _ z.1 = some v ∧ translate v z.2.2 = 0) ∨ bbsE z.1 = some (-x)] := by
    rw [← track_run_eq ip x n0 nh genLbl g t A P (inp (x • bp2)) gensL]
    simp only [relRun, prEvent_norm]
    rfl
  rw [hL]
  let cands : AlgResult A × RState F Lbl → Finset F := fun r =>
    (match relOf A r.1 with
      | some v => (keyPoly ip.iP1 v r.2.issued).roots.toFinset
      | none => ∅) ∪
    (match bbsE r.1 with
      | some e => {-e}
      | none => ∅)
  refine le_trans (prEvent_le_prEvent_add_prEvent_and_not _ _
    (fun z => x ∈ cands (z.1, toRState x z.2.1))) (add_le_add ?_ ?_)
  · have hc := (annex_couple ip x n0 nh genLbl g t hwf A P (inp (x • bp2)) gensL).prEvent_eq
      (fun r => x ∈ cands r)
    simp only [Functor.map_map] at hc
    refine le_of_eq_of_le hc ?_
    rw [← sign_run_eq' n0 nh genLbl t A P (inp (x • bp2)) gensL]
    unfold annexKeyRecReduction
    rw [gens_eq n0 nh g t ip x genLbl]
    simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      map_bind, map_pure]
    rw [bind_pure_comp]
    refine prEvent_mono_of_support _ _ _ fun a _ ha => ?_
    split_ifs with hd
    · obtain ⟨-, hc2⟩ := Classical.choose_spec hd
      have h0 : (Classical.choose hd - x) • bp2 = 0 := by rw [sub_smul, hc2, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hbp2)
    · exact absurd ⟨x, ha, rfl⟩ hd
  · refine le_trans (prEvent_mono_of_support _ _ (fun z => ¬ (z.2.1.issued.map Prod.snd).Nodup)
      fun z hz hEC hnd => hEC.2 ?_) ?_
    · obtain ⟨hE, -⟩ := hEC
      obtain ⟨items, hrows, -, hiss, -, hslots, hnd2, hok⟩ :=
        algRunSt_inv ip x n0 nh genLbl g t A P (inp (x • bp2)) gensL z hz
      have hslot := algRunSt_slot ip x n0 nh genLbl g t A P (inp (x • bp2)) gensL (hnh _ _) z hz
      have hbasis : z.1.basis = z.2.2.map fun ρ => rowEval ρ g t := by
        rw [← track_run_eq ip x n0 nh genLbl g t A P (inp (x • bp2)) gensL] at hz
        obtain ⟨z', hz', rfl⟩ := OracleComp.mem_support_map_peel _ _ hz
        exact track_algRunSt A _ (honestEnvFaithful ip x n0 nh genLbl) g t P _ z' hz'
      rcases hE with ⟨v, hv, hτ⟩ | hb
      · refine Finset.mem_union.mpr (Or.inl ?_)
        simp only [hv, toRState]
        rw [hiss]
        have hrel := relOf_isRelation A z.1 v hv
        refine keyrec_alg x nh hwf items (fun s hs => ⟨(hslots s hs).1, by
            have := (hslots s hs).2; omega⟩) hnd2 hok (by rw [← hiss]; exact hnd) v ?_ hrel.1
          (by rw [← hrows]; exact hτ)
        have := hrel.2.1
        rw [hbasis, List.length_map, hrows] at this
        simp only [rows0, List.length_append, List.length_cons, List.length_map,
          List.length_range] at this
        omega
      · refine Finset.mem_union.mpr (Or.inr ?_)
        simp only [hb, neg_neg, Finset.mem_singleton]
    · refine (algRunSt_coll ip x n0 nh genLbl g t A qs P (inp (x • bp2)) gensL
        (hqs _ _)).trans (le_of_eq ?_)
      rw [Nat.cast_mul, mul_div_assoc]

/-- **R2 for the annex game** (`annexKeyRecStatement`). -/
theorem annexKeyRec (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2) (ip : IssuerParams F) (n0 nh : ℕ)
    (genLbl : List Lbl) (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out) (inp : G2 → Inp)
    (g : G) (qs : ℕ) : annexKeyRecStatement pair bp2 ip n0 nh genLbl ao P inp g qs := by
  intro _ hbp2 hwf hqs hnh
  simp only [keyRecExperiment, prEvent_norm, decide_eq_true_eq]
  have hswap := (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ F) ($ᵗ (Fin (n0 + nh) → F))
    (fun x y => (fun z => (∃ v, relOf (annexAt pair bp2 (x • bp2) ao) z.1 = some v ∧
      translate v z.2 = 0) ∨ bbsE z.1 = some (-x)) <$>
      relRun (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P (inp (x • bp2)) g
        (fun i => y i • g))).prEvent_eq id
  simp only [id_map] at hswap
  refine le_of_eq_of_le hswap ?_
  refine prEvent_bind_le_add_const _ _ _ _ fun y => ?_
  refine prEvent_bind_le_add_const _ _ _ _ fun x => ?_
  exact keyRec_point pair bp2 ip n0 nh genLbl ao P inp g qs x y hbp2 hwf hqs hnh

end Agm.Bbs
