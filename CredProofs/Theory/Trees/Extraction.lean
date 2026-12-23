import CredProofs.Theory.Trees.LayoutBound
import CredProofs.Theory.Trees.Outputs
import CredProofs.Theory.Trees.Restricted

/-! App. D.C. The named multi-round extractor's success bound, optionally restricted to winning outputs. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open CredProofs.Model.Trees.Star

section table

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {Chal Out : Type}
variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] {P n : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (rs : Fin n → List (RoundData M Chal))
  (acc : (Fin P → Chal) → α → Bool) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

/-- **Success with a base satisfying `w`.** -/
theorem prEvent_treeCoreM_and (w : (Fin P → Chal) → α → Bool) :
    Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (treeCoreM rs acc idx ver)).run 0}[
      ∃ c b rs, z.1 = some (c, b, rs) ∧ w c b = true] =
      Pr{let z ← (simulateQ (coins (S := ℕ) + counted T)
        (treeCoreM rs (fun c a => acc c a && w c a) idx ver)).run 0}[z.1.isSome] := by
  rw [run_treeCoreM, run_treeCoreM, prEvent_bind_eq_sum_fintype, prEvent_bind_eq_sum_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  by_cases hacc : acc c (T c) = true
  · by_cases hw : w c (T c) = true
    · simp only [hacc, hw, Bool.and_self, ↓reduceIte, prEvent_map]
      refine prEvent_congr _ _ _ fun z => ?_
      cases z.1 with
      | none => simp
      | some r => exact ⟨fun _ => rfl, fun _ => ⟨c, T c, r, rfl, hw⟩⟩
    · simp only [hacc, hw, Bool.and_false, Bool.false_eq_true, ↓reduceIte, map_pure,
        prEvent_pure_prop, Option.isSome_none, prEvent_map]
      refine (prEvent_eq_zero_of_forall_not _ _ fun z => ?_).trans (by simp)
      rintro ⟨c', b, rs, hz, hw'⟩
      cases hz1 : z.1 with
      | none => simp [hz1] at hz
      | some r =>
        simp only [hz1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl, -⟩ := hz
        exact hw hw'
  · simp [hacc]

end table

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

open Classical in
/-- **The tree extractor restricted to `W`.** -/
theorem treeExtractionMW (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) {ℓ : ℕ}
    (hcons : ∀ t, (Lay.proof t).Consistent S) (hbnd : ∀ t, (Lay.proof t).Bounded ℓ)
    (W : Out → Prop) (Pv : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    (hPv : IsQueryBoundP Pv (· matches .inr _) q) :
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun (restrictS S W) Pv}[b = true] -
        (q + M) * ∑ t, (Lay.proof t).kappa (Fintype.card Chal) ≤
      Pr{let r ← Rewinding.fixedTape.attempt (posRun S Pv q) (treeExtractor S Lay q)}[∃ o ws,
        r.1 = some (o, ws) ∧ S.ok o = true ∧ W o ∧ ∀ t, (Lay.proof t).Good S o (ws t)] := by
  let : MeasurableSpace ((Fin (q + M) → Chal) → RunOut M q Out) := ⊤
  have hε := posRunFaithful (restrictS S W) Pv q hPv
  have hpos : posRun (restrictS S W) Pv q = posRun S Pv q := rfl
  set L1 : ℝ≥0∞ := (q + M) * ∑ t, (Lay.proof t).kappa (Fintype.card Chal)
  have hacc : accRun (restrictS S W) (q := q) = fun c a => accRun S c a && decide (W a.out) := by
    funext c a
    exact accRun_restrict S W c a
  calc _ = (∫⁻ F, Pr{let c ← $ᵗ (Fin (q + M) → Chal)}[accRun (restrictS S W) c (F c) = true]
          ∂𝒟[fixedTape.eagerTable (posRun S Pv q)]) - L1 := by
        rw [← hpos, avg_acc_eq (restrictS S W) Pv q, hε]
    _ ≤ ∫⁻ F, (Pr{let c ← $ᵗ (Fin (q + M) → Chal)}[accRun (restrictS S W) c (F c) = true] -
          L1) ∂𝒟[fixedTape.eagerTable (posRun S Pv q)] :=
        lintegral_sub_le _ _ _
    _ ≤ ∫⁻ F, Pr{let r ← treeMOut S Lay <$> treeMRun S Lay q F}[∃ o ws,
          r.1 = some (o, ws) ∧ W o] ∂𝒟[fixedTape.eagerTable (posRun S Pv q)] := by
        refine lintegral_mono fun F => ?_
        have h := treeTableM_layout_success F Lay.proof (accRun (restrictS S W)) (fun i r => r.idx i)
          (verRun S) hbnd (accRun_hT (restrictS S W) F)
        have e1 : Pr{let r ← treeMOut S Lay <$> treeMRun S Lay q F}[∃ o ws,
              r.1 = some (o, ws) ∧ W o] =
            Pr{let z ← (simulateQ (coins (S := ℕ) + counted F) (treeCoreM (fun t => (Lay.proof t).rounds)
              (accRun (restrictS S W)) (fun i r => r.idx i) (verRun S))).run 0}[z.1.isSome] := by
          rw [hacc, ← prEvent_treeCoreM_and]
          simp only [treeMRun, treeMOut, Functor.map_map]
          refine prEvent_congr _ _ _ fun z => ?_
          cases z.1 with
          | none => simp
          | some r => obtain ⟨c, b, rs⟩ := r; simp
        rw [e1]
        simpa only [Nat.cast_add] using h
    _ = Pr{let r ← Rewinding.fixedTape.attempt (posRun S Pv q) (treeExtractor S Lay q)}[∃ o ws,
          r.1 = some (o, ws) ∧ W o] := by
        rw [(treeExtractor_evalDistEq S Lay Pv q).prEvent_eq, prEvent_bind_eq_lintegral_of_discrete]
    _ ≤ _ := by
        refine prEvent_mono_of_support _ _ _ fun r hr hw => ?_
        obtain ⟨o, ws, hr1, hwo⟩ := hw
        rcases r with ⟨a, k⟩
        change a = some (o, ws) at hr1
        subst a
        obtain ⟨hok, hgood⟩ := treeExtractorSound S Lay ℓ hcons hbnd q Pv o ws k hr
        exact ⟨o, ws, rfl, hok, hwo, hgood⟩

/-- The probability of extracting correct witnesses for the accepted base output. -/
theorem treeExtractor_success (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) {ℓ : ℕ}
    (hc : ∀ t, (Lay.proof t).Consistent S) (hb : ∀ t, (Lay.proof t).Bounded ℓ)
    (q : ℕ) (Pv : OracleComp (ProverSpec H Chal) Out) (hPv : IsQueryBoundP Pv (· matches .inr _) q) :
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun S Pv}[b = true] - (q + M) * ∑ t, (Lay.proof t).kappa (Fintype.card Chal) ≤
      Pr{let r ← fixedTape.attempt (posRun S Pv q) (treeExtractor S Lay q)}[∃ o ws,
        r.1 = some (o, ws) ∧ S.ok o = true ∧ ∀ t, (Lay.proof t).Good S o (ws t)] := by
  have h := treeExtractionMW S Lay hc hb (fun _ => True) Pv q hPv
  have he : restrictS S (fun _ => True) = S := by simp [restrictS]
  rw [he] at h
  simpa only [true_and] using h

end Socket

end CredProofs.Model.Trees
