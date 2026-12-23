import CredProofs.Theory.Trees.Success

/-! App. D.C. The table bound in the units of the frozen socket statement. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open CredProofs.Model.Trees.Star

variable {M : ℕ} {Chal Out : Type} [DecidableEq Chal] [Fintype Chal]

omit [DecidableEq Chal] in
theorem LayoutProof.roundOK (lp : LayoutProof M Chal Out) {ℓ : ℕ} (hb : lp.Bounded ℓ) :
    ∀ ρ ∈ lp.rounds, RoundOK ρ := by
  intro ρ hρ
  cases lp with
  | pair i κ =>
    simp only [LayoutProof.rounds, List.mem_singleton] at hρ
    subst ρ
    exact ⟨κ.ell, (one_mul _).symm, fun x => (hb.1 x).1, fun x => (hb.1 x).2⟩
  | tree μ rnd ts A Q Pre tf stmtOf proofOf =>
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hρ
    have hr := (hb.2 r).2.1
    exact ⟨(ts.round r).ell, rfl, fun x => (hr x).1, fun x => (hr x).2⟩

omit [DecidableEq Chal] in
theorem roundDelta_le_need (ρ : RoundData M Chal) :
    roundDelta (Chal := Chal) ρ ≤ (ρ.need : ℝ≥0∞) / Fintype.card Chal := by
  unfold roundDelta
  gcongr
  exact min_le_left _ _

omit [DecidableEq Chal] in
/-- Truncating a per-round fraction to one can only decrease the reported knowledge error. -/
theorem LayoutProof.rounds_loss_le (lp : LayoutProof M Chal Out) :
    1 - (lp.rounds.map fun ρ => 1 - roundDelta (Chal := Chal) ρ).prod ≤
      lp.kappa (Fintype.card Chal) := by
  cases lp with
  | pair i κ =>
    simp only [LayoutProof.rounds, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, LayoutProof.kappa]
    rw [ENNReal.sub_sub_cancel one_ne_top (roundDelta_le_one _)]
    exact roundDelta_le_need _
  | tree μ rnd ts A Q Pre tf stmtOf proofOf =>
    simp only [LayoutProof.rounds, List.map_ofFn, List.prod_ofFn, LayoutProof.kappa, treeKappa,
      Function.comp_apply]
    apply tsub_le_tsub_left
    apply Finset.prod_le_prod
    intro r _
    apply tsub_le_tsub_left
    convert roundDelta_le_need (⟨rnd r, ts.arity r - 1,
      (ts.arity r - 1) * (ts.round r).ell, (ts.round r).compat⟩ : RoundData M Chal) using 1
    simp

variable [SampleableType Chal] {P n : ℕ} {α : Type}

/-- The fixed-table success inequality for the error measure of an arbitrary layout. -/
theorem treeTableM_layout_success (T : (Fin P → Chal) → α) (lay : Fin n → LayoutProof M Chal Out)
    (acc : (Fin P → Chal) → α → Bool) (idx : Fin M → α → Option (Fin P))
    (ver : Fin M → α → Chal → Bool) {ℓ : ℕ} (hb : ∀ t, (lay t).Bounded ℓ)
    (hacc : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true) :
    Pr{let c ← $ᵗ (Fin P → Chal)}[acc c (T c) = true] -
        P * ∑ t, (lay t).kappa (Fintype.card Chal) ≤
      Pr{let z ← (simulateQ (coins (S := ℕ) + counted T)
        (treeCoreM (fun t => (lay t).rounds) acc idx ver)).run 0}[z.1.isSome] := by
  have h := treeTableM_success T (fun t => (lay t).rounds) acc idx ver
    (fun t => (lay t).roundOK (hb t)) (fun c hc t => by
      simp only [leafOK, List.all_eq_true]
      intro ρ _
      obtain ⟨j,hj,hv⟩ := hacc c hc ρ.entry
      simpa only [hj] using hv)
  refine (tsub_le_tsub_left ?_ _).trans h
  rw [← Finset.sum_mul, mul_comm]
  gcongr with t
  exact (lay t).rounds_loss_le

end Socket

end CredProofs.Model.Trees
