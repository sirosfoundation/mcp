-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.AnnexProof
import Agm.Proofs.R2Proof
import Agm.Top

/-!
# P6 The annex composition (`annexConcrete`)

For each issuer key `x` and challenge vector `y`, an accepted run gives the BBS pair and A3b for
every entry (from witnesses: `annex_good`), or a relation whose translation is nonzero (R1's
event) or vanishes (R2's event), or Theorem B's bad event (`algRun_loss`, `(q + k + 1)/N` with
`ℓ = 1`; `run_point`). Integrating over `y` and `x` (`prEvent_bind_le_add3`), R1
(`annexRelDL` with `honestEnvFaithful`) bounds the first relation event by DL plus `1/N`, and R2
(`annexKeyRec`) the second by key recovery plus `q_s²/N`.
-/

namespace Agm

open OracleComp OracleSpec ENNReal Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]
variable {k : ℕ} {StmtB ProofB CommitB StmtR ProofR CommitR Out : Type}
variable [SampleableType F] [Fintype F] [DecidableEq F] [DecidableEq G]
variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]

omit [Fintype F] in
/-- An accepted result with witnesses for all proofs: `ok`, the BBS pair and A3b for every
entry. -/
theorem annex_good (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR F Out)
    (IB : AlgInst F G A.fsB) (IR : AlgInst F G A.fsR) (hB : IB.Sound) (hR : IR.Sound)
    {E : Type} {ER : E → Type} (env : Env unifSpec G E ER) {Inp : Type}
    (P : AlgProver F G (HashIn StmtB CommitB StmtR CommitR) E ER Inp Out) (inp : Inp)
    (gens : List G) (r : AlgResult (annexAlg A IB IR))
    (hr : r ∈ support (algRun (annexAlg A IB IR) env P inp gens)) (hacc : r.acc = true)
    (hall : AllWitnesses (annexAlg A IB IR) r) :
    A.ok r.out = true ∧ ∃ π₂ : (i : Fin (k + 1)) → annexFam ProofB ProofR i,
      A.fsB.TranscriptPair (A.stmtB r.out) (A.proofB r.out) (π₂ 0) ∧
        ∀ e : Fin k, A3b A r.out (π₂ 0) e (π₂ e.succ) := by
  obtain ⟨hok, hck⟩ := algRun_acc (annexAlg A IB IR) env P inp gens r hr hacc
  let w : (i : Fin (k + 1)) → ((annexAlg A IB IR).inst i).Wit
      ((annexAlg A IB IR).S.stmt i r.out) := fun i => Classical.choose (hall i)
  have hp : StarPairs (annexSetting A) r.out (secondProofs (annexAlg A IB IR) r.out w) := fun i =>
    (annexInst_sound A IB IR hB hR i).2.2 _ _ (w i) (Classical.choose_spec (hall i)).2 (hck i)
  exact ⟨hok, _, ((annexStarPairs_iff A r.out _).mp hp).1, fun e => annexEntryPairs A r.out _ hp e⟩

end Agm

namespace Agm.Bbs

open OracleComp OracleSpec ENNReal Star

variable {F G G2 GT Lbl CtxB CtxR Out : Type} {k : ℕ}
variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G2] [Module F G2]
variable [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT] [DecidableEq Lbl]
variable [DecidableEq CtxB] [DecidableEq CtxR] [SampleableType F] [Fintype F]

/-- Two sampling instances of one type give the same probabilities. -/
theorem prEvent_sample_congr {α : Type} (i1 i2 : SampleableType α) (f : α → ProbComp Prop) :
    prEvent (@uniformSample α i1 >>= f) = prEvent (@uniformSample α i2 >>= f) := by
  have h := @SampleableType.map_uniformSample_evalDistEq_of_bijective α α i1 i2 id
    Function.bijective_id
  simp only [id_map] at h
  simpa using (h.bind_left f).prEvent_eq id

theorem add4_le {a b c d e f : ℝ≥0∞} (h : b ≤ e + f) : a + b + c + d ≤ a + e + c + (d + f) :=
  calc a + b + c + d ≤ a + (e + f) + c + d := by gcongr
    _ = a + e + c + (d + f) := by ring

theorem add_fin {a g d r k l c : ℝ≥0∞} (h1 : a ≤ g + d + r + l) (h2 : r ≤ k + c) :
    a ≤ g + k + d + (l + c) :=
  h1.trans (calc g + d + r + l ≤ g + d + (k + c) + l := by gcongr
    _ = g + k + d + (l + c) := by ring)

/-- **One key, one challenge vector**: acceptance is at most the good event, R1's and R2's events
and Theorem B's loss. -/
theorem run_point (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2) (ip : IssuerParams F) (n0 nh : ℕ)
    (genLbl : List Lbl) (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out) (inp : G2 → Inp)
    (g : G) (q : ℕ) (hF : 2 ^ 66 ≤ Fintype.card F)
    (hq : ∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun x => x.value.data.isHash = true) q) (x : F) (y : Fin (n0 + nh) → F) :
    Pr{let z ← relRun (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
        (inp (x • bp2)) g (fun i => y i • g)}[z.1.acc = true] ≤
      Pr{let z ← relRun (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
          (inp (x • bp2)) g (fun i => y i • g)}[z.1.acc = true ∧ ao.ok z.1.out = true ∧
        ∃ π₂ : (i : Fin (k + 1)) → annexFam (Proof F) (Range.Proof F G) i,
          (fs ⟨pair, bp2, x • bp2⟩).TranscriptPair (ao.stmtB z.1.out) (ao.proofB z.1.out) (π₂ 0) ∧
          ∀ e : Fin k, A3b (annexData ⟨pair, bp2, x • bp2⟩ ao.stmtB ao.proofB ao.stmtR ao.proofR
            ao.ok) z.1.out (π₂ 0) e (π₂ e.succ)] +
      Pr{let z ← relRun (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
          (inp (x • bp2)) g (fun i => y i • g)}[
          ∃ v, relOf (annexAt pair bp2 (x • bp2) ao) z.1 = some v ∧ translate v z.2 ≠ 0] +
      Pr{let z ← relRun (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
          (inp (x • bp2)) g (fun i => y i • g)}[
          (∃ v, relOf _ z.1 = some v ∧ translate v z.2 = 0) ∨ bbsE z.1 = some (-x)] +
      ((q + k + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  set A := annexAt pair bp2 (x • bp2) ao
  set X := honestEnv (G := G) ip x n0 nh genLbl
  set t : Fin (n0 + nh) → G := fun i => y i • g
  set gens := (X.gens g t).map Prod.fst
  have hS := (annexInst_sound (annexData ⟨pair, bp2, x • bp2⟩ ao.stmtB ao.proofB ao.stmtR ao.proofR
    ao.ok) _ _ (Bbs.instSound (Ctx := CtxB) ⟨pair, bp2, x • bp2⟩ hF)
    (Range.instSound (F := F) (G := G) (Ctx := CtxR)))
  have hB := annexBadBound (annexData ⟨pair, bp2, x • bp2⟩ ao.stmtB ao.proofB ao.stmtR ao.proofR
    ao.ok) _ _ (Bbs.instSound (Ctx := CtxB) ⟨pair, bp2, x • bp2⟩ hF).1
    (Range.instSound (F := F) (G := G) (Ctx := CtxR)).1
  have hloss := algRun_loss A (X.track g t) P (inp (x • bp2)) gens q (fun i => (hS i).2.1) hB
    (hq _ _)
  have hloss' : Pr{let z ← relRun A X P (inp (x • bp2)) g t}[
      z.1.acc = true ∧ ¬ (AllWitnesses A z.1 ∨ HasRelation A z.1)] ≤
      ((q + k + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
    have e : Pr{let z ← relRun A X P (inp (x • bp2)) g t}[
        z.1.acc = true ∧ ¬ (AllWitnesses A z.1 ∨ HasRelation A z.1)] =
        Pr{let r ← algRun A (X.track g t) P (inp (x • bp2)) gens}[
          r.acc = true ∧ ¬ (AllWitnesses A r ∨ HasRelation A r)] := by
      simp only [relRun, algRun, prEvent_norm]
      rfl
    rw [e]
    refine hloss.trans (le_of_eq ?_)
    rw [show (A.ell : ℝ≥0∞) = 1 from rfl, mul_one_div, ← ENNReal.add_div]
    congr 1
    push_cast
    ring
  refine le_trans (prEvent_le_prEvent_add_prEvent_and_not (relRun A X P (inp (x • bp2)) g t)
    (fun z => z.1.acc = true)
    (fun z => z.1.acc = true ∧ (AllWitnesses A z.1 ∨ HasRelation A z.1))) (add_le_add ?_ ?_)
  · refine (prEvent_mono_of_support _ _ _ fun z hz h => ?_).trans
      ((prEvent_or_le _ _ _).trans (le_of_le_of_eq (add_le_add le_rfl (prEvent_or_le _ _ _))
        (add_assoc _ _ _).symm))
    obtain ⟨hacc, hh⟩ := h
    rcases hh with hall | ⟨v, hv⟩
    · left
      have hz1 : z.1 ∈ support (algRun A (X.track g t) P (inp (x • bp2)) gens) := by
        simp only [relRun] at hz
        obtain ⟨z', hz', hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp only [algRun, support_map, Set.mem_image]
        exact ⟨z', hz', rfl⟩
      exact ⟨hacc, annex_good _ _ _ (Bbs.instSound (Ctx := CtxB) ⟨pair, bp2, x • bp2⟩ hF)
        (Range.instSound (F := F) (G := G) (Ctx := CtxR)) (X.track g t) P (inp (x • bp2)) gens
        z.1 hz1 hacc hall⟩
    · by_cases hτ : translate v z.2 = 0
      · exact Or.inr (Or.inr (Or.inl ⟨v, hv, hτ⟩))
      · exact Or.inr (Or.inl ⟨v, hv, hτ⟩)
  · exact (prEvent_mono_of_support (relRun A X P (inp (x • bp2)) g t) _
      (fun z => z.1.acc = true ∧ ¬ (AllWitnesses A z.1 ∨ HasRelation A z.1))
      fun z _ h => ⟨h.1, fun h' => h.2 ⟨h.1, h'⟩⟩).trans hloss'

/-- **The annex composition** (`annexConcreteStatement`). -/
theorem annexConcrete (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2) (ip : IssuerParams F) (n0 nh : ℕ)
    (genLbl : List Lbl) (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out) (inp : G2 → Inp)
    (g : G) (q qs : ℕ) : annexConcreteStatement pair bp2 ip n0 nh genLbl ao P inp g q qs := by
  intro hg hbp2 hwf hF hq hqs hnh
  have hR2 := annexKeyRec pair bp2 ip n0 nh genLbl ao P inp g qs hg hbp2 hwf hqs hnh
  have hmain :
      Pr{let x ← $ᵗ F; let y ← $ᵗ (Fin (n0 + nh) → F)
         let z ← relRun (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
           (inp (x • bp2)) g (fun i => y i • g)}[z.1.acc = true] ≤
      Pr{let x ← $ᵗ F; let y ← $ᵗ (Fin (n0 + nh) → F)
         let z ← relRun (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
           (inp (x • bp2)) g (fun i => y i • g)}[z.1.acc = true ∧ ao.ok z.1.out = true ∧
        ∃ π₂ : (i : Fin (k + 1)) → annexFam (Proof F) (Range.Proof F G) i,
          (fs ⟨pair, bp2, x • bp2⟩).TranscriptPair (ao.stmtB z.1.out) (ao.proofB z.1.out) (π₂ 0) ∧
          ∀ e : Fin k, A3b (annexData ⟨pair, bp2, x • bp2⟩ ao.stmtB ao.proofB ao.stmtR ao.proofR
            ao.ok) z.1.out (π₂ 0) e (π₂ e.succ)] +
      Pr{let x ← $ᵗ F
         let b ← DiffieHellman.dlogExperiment g (affReduction
           (relFinder (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
             (inp (x • bp2))))}[b = true] +
      Pr{let x ← $ᵗ F; let y ← $ᵗ (Fin (n0 + nh) → F)
         let z ← relRun (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
           (inp (x • bp2)) g (fun i => y i • g)}[
        (∃ v, relOf _ z.1 = some v ∧ translate v z.2 = 0) ∨ bbsE z.1 = some (-x)] +
      (((q + k + 1 : ℕ) : ℝ≥0∞) / Fintype.card F + 1 / Fintype.card F) := by
    refine prEvent_bind_le_add3 _ _ _ _ _ _ fun x => ?_
    have hy := prEvent_bind_le_add3 ($ᵗ (Fin (n0 + nh) → F)) _ _ _ _ _
      fun y => run_point pair bp2 ip n0 nh genLbl ao P inp g q hF hq x y
    have hR1 := annexRelDL pair bp2 ip n0 nh genLbl ao P inp g x
      (honestEnvFaithful ip x n0 nh genLbl) hg
    rw [← prEvent_sample_congr instSampleableTypeFinFunc] at hR1
    exact hy.trans (add4_le hR1)
  have hT : ((q + k + 1 + 1 + qs * qs : ℕ) : ℝ≥0∞) / Fintype.card F =
      ((q + k + 1 : ℕ) : ℝ≥0∞) / Fintype.card F + 1 / Fintype.card F +
        ((qs * qs : ℕ) : ℝ≥0∞) / Fintype.card F := by
    rw [← ENNReal.add_div, ← ENNReal.add_div]
    congr 1
    push_cast
    ring
  rw [hT, tsub_le_iff_right, tsub_le_iff_right, tsub_le_iff_right]
  exact add_fin hmain hR2

end Agm.Bbs
