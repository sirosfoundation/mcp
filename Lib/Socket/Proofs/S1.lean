-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.S1

/-!
# P1.24 (S1) Completeness

`s1 : s1Statement h δ`. For a fixed oracle function `f` the presentation draws fresh openings and
runs the provers in order (`seqDep`); with every opening valid:

* `prEvent_seqDep_none_le`: some prover returns `INVALID` with probability at most `Σ_i δ_i`
  (union bound over the marginals of `seqDep`);
* when every prover returns a proof, the assembled output passes `ok` and carries the statements
  and proofs (`AssembleOK`), and every proof is accepted with `f`'s answer to its hash input
  (`ProverComplete`, `support_seqDep`).
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

open Star

theorem simulateQ_seqDep {ι : Type} {spec : OracleSpec ι} {M : Type → Type} [Monad M]
    [LawfulMonad M] (impl : QueryImpl spec M) :
    ∀ {n : ℕ} {β : Fin n → Type} (g : (i : Fin n) → OracleComp spec (β i)),
      simulateQ impl (seqDep g) = seqDep fun i => simulateQ impl (g i)
  | 0, _, _ => by simp [seqDep]
  | n + 1, β, g => by
      simp only [seqDep, simulateQ_bind, simulateQ_pure]
      rw [simulateQ_seqDep impl (β := fun i => β i.succ) fun i => g i.succ]

theorem support_seqDep : ∀ {n : ℕ} {β : Fin n → Type} (g : (i : Fin n) → ProbComp (β i))
    (r : (i : Fin n) → β i), r ∈ support (seqDep g) → ∀ i, r i ∈ support (g i)
  | 0, _, _, _, _, i => i.elim0
  | n + 1, β, g, r, hr, i => by
      simp only [seqDep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨a, ha, rest, hrest, rfl⟩ := hr
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using support_seqDep (β := fun i => β i.succ) (fun i => g i.succ) rest hrest j

theorem prEvent_seqDep_none_le : ∀ {n : ℕ} {β : Fin n → Type}
    (g : (i : Fin n) → ProbComp (Option (β i))),
    Pr{let r ← seqDep (β := fun i => Option (β i)) g}[∃ i, r i = none] ≤
      ∑ i, Pr{let x ← g i}[x = none]
  | 0, _, _ => by simp [seqDep]
  | n + 1, β, g => by
      have ih := prEvent_seqDep_none_le (β := fun i => β i.succ) fun i => g i.succ
      rw [Fin.sum_univ_succ]
      simp only [seqDep]
      refine (prEvent_mono _ _ (fun r => r 0 = none ∨ ∃ j : Fin n, r j.succ = none)
        fun r hr => by rwa [Fin.exists_fin_succ] at hr).trans ((prEvent_or_le _ _ _).trans ?_)
      refine add_le_add ?_ ?_
      · refine le_trans (prEvent_bind_mono_of_forall_le _ _ (fun a => (pure a : ProbComp _)) _
          (· = none) fun a => ?_) (le_of_eq (by rw [bind_pure]))
        by_cases ha : a = none
        · simp only [ha]
          simp
        · simp [ha]
      · refine prEvent_bind_le_of_forall_le _ _ _ fun a => ?_
        refine le_of_eq_of_le ?_ ih
        simp [map_eq_bind_pure_comp]

theorem le_prEvent_bind_of_support {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (q : β → Prop) {ε : ℝ≥0∞} (h : ∀ a ∈ support mx, ε ≤ Pr{let y ← f a}[q y]) :
    ε ≤ Pr{let y ← mx >>= f}[q y] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete]
  calc ε = ∫⁻ _, ε ∂𝒟[mx] := by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]
    _ ≤ _ := lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ h)

variable {H Chal : Type} [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]

omit [DecidableEq H] [DecidableEq Chal] [SampleableType Chal] in
/-- A fixed oracle function passes a lifted computation through. -/
theorem fnImpl_liftComp (f : H → Chal) {α : Type} (oa : ProbComp α) :
    simulateQ (fnImpl f) (liftComp oa (unifSpec + (H →ₒ Chal))) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t g ih =>
    simp only [liftComp_bind, simulateQ_bind]
    have hq : simulateQ (fnImpl f) (liftComp (liftM (unifSpec.query t) : ProbComp _)
        (unifSpec + (H →ₒ Chal))) = liftM (unifSpec.query t) := by
      simp only [liftComp_query]
      change simulateQ (fnImpl f) (liftM ((unifSpec + (H →ₒ Chal)).query (.inl t))) = _
      rw [simulateQ_spec_query]
      rfl
    rw [hq]
    exact bind_congr fun u => ih u

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {Out : Type}
  {S : StarSetting m Stmt Proof Commit H Chal Out}

omit [DecidableEq H] [SampleableType Chal] in
/-- **(S1) Completeness.** -/
theorem s1 (h : Honest S) (δ : Fin m → ℝ≥0∞) : s1Statement h δ := by
  intro hc hasm req cred hv f
  unfold Honest.present
  simp only [simulateQ_bind, fnImpl_liftComp, simulateQ_pure, simulateQ_seqDep]
  refine le_prEvent_bind_of_support _ _ _ fun o ho => ?_
  set g : (i : Fin m) → ProbComp (Option (Proof i)) := fun i =>
    simulateQ (fnImpl f) (h.prover i (h.stmt i (h.pub req cred o)) (h.wit i cred o))
  have hnone := (prEvent_seqDep_none_le g).trans
    (Finset.sum_le_sum fun i _ => (hc i _ _ (hv o ho i) f).1)
  calc 1 - ∑ i, δ i ≤ 1 - Pr{let r ← seqDep (β := fun i => Option (Proof i)) g}[
        ∃ i, r i = none] := tsub_le_tsub_left hnone 1
    _ = Pr{let r ← seqDep (β := fun i => Option (Proof i)) g}[¬ ∃ i, r i = none] :=
        (prEvent_not_eq_one_sub _ _).symm
    _ ≤ _ := by
        simp only [bind_pure_comp]
        rw [Functor.map_map]
        refine prEvent_mono_of_support _ _ _ fun rs hrs hn => ?_
        have hall : ∀ i, (rs i).isSome := fun i =>
          Option.isSome_iff_ne_none.mpr fun e => hn ⟨i, e⟩
        have ha : allSome rs = some fun i => (rs i).get (hall i) := by
          simp only [allSome, dite_eq_left hall]
        obtain ⟨hok, hsp⟩ := hasm req cred o ho fun i => (rs i).get (hall i)
        refine ⟨_, by rw [ha]; rfl, ?_⟩
        simp only [StarSetting.accepts, hok, Bool.true_and, List.all_eq_true, List.mem_finRange,
          forall_const]
        intro i
        rw [StarSetting.hashOf, (hsp i).1, (hsp i).2]
        refine (hc i _ _ (hv o ho i) f).2 _ ?_
        rw [Option.some_get]
        exact support_seqDep g rs hrs i

end Socket
