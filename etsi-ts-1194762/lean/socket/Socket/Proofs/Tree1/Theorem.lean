-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree1.Facts

/-!
# P4.9 (XT₁) Tree extraction for one-round trees: the theorem

**`xtOneRound : xtOneRoundStatement S Lay ℓ`**, with the extractor `treeAlg S Lay q`. As (X′):
* `treeAlg_evalDistEq`: under the fixed-tape reset policy the extractor is the tree algorithm
  on one random eager table of the positional run (VCV-io's `attempt_eagerTable`);
* success: `ε` is the average over the tables of the accepted centres (Theorem A's `avg_acc_eq`,
  `posRunFaithful`); on each table the loss is at most `(q + M)·Σ_t need_t/N`
  (`treeTable_success`), which is at most `(q + M)·Σ_t κ_t` unless some `κ_t = 1`
  (`need_div_le_kappa`); every output has `ok` and right witnesses (`treeCore_shape`,
  `good_of_sel`);
* cost: at most `1 + (q + M)·Σ_t need_t ≤ 1 + (q + M)·ℓ·Σ_t (K_t − 1)` runs
  (`treeTable_cost`, `need_le_size`).
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- The extractor's output on a table run's result. -/
def treeOut (S : StarSetting M Stmt Proof Commit H Chal Out) {q n : ℕ}
    (Lay : TreeLayout M Chal Out n) :
    Option ((Fin (q + M) → Chal) × RunOut M q Out × (Fin n → List (Chal × RunOut M q Out))) ×
      ℕ → Option (Out × ((t : Fin n) → (Lay.proof t).Wit S)) × ℕ :=
  fun z => (z.1.map fun r => (r.2.1.out, fun t => buildWit S r.2.1.out (r.2.2 t) (Lay.proof t)),
    z.2)

/-- The tree algorithm on a table of run outputs, with its count. -/
noncomputable def treeTableRun (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) (q : ℕ) (F : (Fin (q + M) → Chal) → RunOut M q Out) :
    ProbComp (Option ((Fin (q + M) → Chal) × RunOut M q Out ×
      (Fin n → List (Chal × RunOut M q Out))) × ℕ) :=
  (simulateQ (coins (S := ℕ) + counted F)
    (treeCore Lay.proof (accRun S) (fun i r => r.idx i) (verRun S))).run 0

omit [DecidableEq H] [Inhabited Chal] in
theorem treeAlg_run (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) (q : ℕ) (F : (Fin (q + M) → Chal) → RunOut M q Out) :
    (simulateQ (coins (S := ℕ) + counted F) (treeAlg S Lay q)).run 0 =
      treeOut S Lay <$> treeTableRun S Lay q F := by
  rw [treeAlg, simulateQ_map, StateT.run_map]
  rfl

/-- **The lift.** -/
theorem treeAlg_evalDistEq (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) (Pv : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    Rewinding.fixedTape.attempt (posRun S Pv q) (treeAlg S Lay q) =ᵈ (do
      let F ← fixedTape.eagerTable (posRun S Pv q)
      treeOut S Lay <$> treeTableRun S Lay q F) := by
  have h := ResetPolicy.attempt_eagerTable fixedTape (posRun S Pv q) (treeAlg S Lay q)
  simp only [treeAlg_run] at h
  exact h

/-- **(XT₁) Tree extraction for one-round trees.** -/
theorem xtOneRound (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) (ℓ : ℕ) : xtOneRoundStatement S Lay ℓ := by
  intro hone hcons hbnd q
  choose e he using fun t => (Lay.proof t).entry_exists (hbnd t)
  choose ell hneed hself hcard hellℓ using fun t => (Lay.proof t).slot_facts (hbnd t)
  refine ⟨treeAlg S Lay q, fun Pv hPv => ⟨?_, ?_⟩⟩
  · let : MeasurableSpace ((Fin (q + M) → Chal) → RunOut M q Out) := ⊤
    let : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    set N := Fintype.card Chal
    set L1 : ℝ≥0∞ := ((q + M : ℕ) * ∑ t, (Lay.proof t).need : ℝ≥0∞) / N
    have hε := posRunFaithful S Pv q hPv
    -- the loss of the tables, then the good outputs
    have hmain : Pr{let b ← starVerifyRun S Pv}[b = true] - L1 ≤
        Pr{let r ← Rewinding.fixedTape.attempt (posRun S Pv q) (treeAlg S Lay q)}[
          ∃ o ws, r.1 = some (o, ws) ∧ S.ok o = true ∧ ∀ t, (Lay.proof t).Good S o (ws t)] := by
      calc _ = (∫⁻ F, Pr{let c ← $ᵗ (Fin (q + M) → Chal)}[accRun S c (F c) = true]
              ∂𝒟[fixedTape.eagerTable (posRun S Pv q)]) - L1 := by
            rw [avg_acc_eq S Pv q, hε]
        _ ≤ ∫⁻ F, (Pr{let c ← $ᵗ (Fin (q + M) → Chal)}[accRun S c (F c) = true] - L1)
              ∂𝒟[fixedTape.eagerTable (posRun S Pv q)] :=
            lintegral_sub_le _ _ _
        _ ≤ ∫⁻ F, Pr{let r ← treeOut S Lay <$> treeTableRun S Lay q F}[r.1.isSome]
              ∂𝒟[fixedTape.eagerTable (posRun S Pv q)] := by
            refine lintegral_mono fun F => ?_
            have h := treeTable_success F Lay.proof (accRun S) (fun i r => r.idx i) (verRun S) e
              he ell hneed hself hcard (accRun_hT S F)
            have e1 : Pr{let r ← treeOut S Lay <$> treeTableRun S Lay q F}[r.1.isSome] =
                Pr{let z ← treeTableRun S Lay q F}[z.1.isSome] := by
              simp only [treeOut, treeTableRun, Functor.map_map, Option.isSome_map]
            rw [e1]
            exact h
        _ = Pr{let r ← Rewinding.fixedTape.attempt (posRun S Pv q) (treeAlg S Lay q)}[
              r.1.isSome] := by
            rw [(treeAlg_evalDistEq S Lay Pv q).prEvent_eq, prEvent_bind_eq_lintegral_of_discrete]
        _ ≤ _ := by
            refine prEvent_mono_of_support _ _ _ fun r hr hsome => ?_
            obtain ⟨⟨o, ws⟩, hr1⟩ := Option.isSome_iff_exists.mp hsome
            refine ⟨o, ws, hr1, ?_⟩
            rw [support_eq_of_evalDistEq (treeAlg_evalDistEq S Lay Pv q),
              mem_support_bind_iff] at hr
            obtain ⟨F, hF, hr⟩ := hr
            rw [support_map, Set.mem_image] at hr
            obtain ⟨z, hz, rfl⟩ := hr
            cases hz1 : z.1 with
            | none => simp [treeOut, hz1] at hr1
            | some y =>
              obtain ⟨c, b, rs⟩ := y
              simp only [treeOut, hz1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr1
              obtain ⟨rfl, rfl⟩ := hr1
              obtain ⟨rfl, hacc, hrounds⟩ := treeCore_shape F Lay.proof (accRun S)
                (fun i r => r.idx i) (verRun S) e he hz hz1
              refine ⟨accRun_ok S hacc, fun t => ?_⟩
              obtain ⟨j, hj, hlen, hall, hpw, -⟩ := hrounds t
              exact good_of_sel S Pv hF hacc (Lay.proof t) (hcons t) (hbnd t) (hone t) (he t) hj
                (rs t) hlen (fun y hy => ⟨⟨(hall y hy).1, (hall y hy).2.1, (hall y hy).2.2.1,
                  (hall y hy).2.2.2.1⟩, (hall y hy).2.2.2.2⟩) hpw
    by_cases hk : ∀ t, ((Lay.proof t).need : ℝ≥0∞) / N ≤ (Lay.proof t).kappa N
    · refine le_trans (tsub_le_tsub_left ?_ _) hmain
      calc L1 = (q + M : ℝ≥0∞) * ∑ t, ((Lay.proof t).need : ℝ≥0∞) / N := by
            simp only [L1, div_eq_mul_inv, Finset.sum_mul, Nat.cast_add, Nat.cast_sum, mul_assoc]
        _ ≤ _ := by gcongr with t; exact hk t
    · push Not at hk
      obtain ⟨t, ht⟩ := hk
      have hk1 : 1 ≤ (Lay.proof t).kappa N :=
        ((Lay.proof t).need_div_le_kappa (hbnd t) (hone t) N).resolve_left (not_le.mpr ht)
      have hM : (1 : ℝ≥0∞) ≤ q + M := by
        have := (e t).isLt
        exact_mod_cast (show 1 ≤ q + M by omega)
      refine le_of_eq_of_le (tsub_eq_zero_of_le ?_) zero_le
      calc Pr{let b ← starVerifyRun S Pv}[b = true] ≤ 1 := prEvent_le_one _
        _ ≤ (q + M) * (Lay.proof t).kappa N := one_le_mul hM hk1
        _ ≤ (q + M) * ∑ t, (Lay.proof t).kappa N := by
            gcongr
            exact Finset.single_le_sum (f := fun t => (Lay.proof t).kappa N)
              (fun _ _ => zero_le) (Finset.mem_univ t)
  · rw [expRuns_eq_expectedCalls,
      expectedCalls_eq_of_evalDistEq (treeAlg_evalDistEq S Lay Pv q)]
    let : MeasurableSpace ((Fin (q + M) → Chal) → RunOut M q Out) := ⊤
    rw [expectedCalls_bind]
    calc _ ≤ ∫⁻ _F, (1 + ((q + M : ℕ) * ∑ t, (Lay.proof t).need : ℝ≥0∞))
          ∂𝒟[fixedTape.eagerTable (posRun S Pv q)] := by
          refine lintegral_mono fun F => ?_
          have hm := expectedCalls_map_output (fun y : Option ((Fin (q + M) → Chal) ×
              RunOut M q Out × (Fin n → List (Chal × RunOut M q Out))) =>
              y.map fun r => (r.2.1.out, fun t => buildWit S r.2.1.out (r.2.2 t) (Lay.proof t)))
            (treeTableRun S Lay q F)
          rw [show treeOut S Lay = fun z => (z.1.map fun r => (r.2.1.out, fun t =>
            buildWit S r.2.1.out (r.2.2 t) (Lay.proof t)), z.2) from rfl, hm]
          exact treeTable_cost F Lay.proof (accRun S) (fun i r => r.idx i) (verRun S) e he
            (accRun_hT S F)
      _ = 1 + ((q + M : ℕ) * ∑ t, (Lay.proof t).need : ℝ≥0∞) := by
          rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]
      _ ≤ _ := by
          rw [mul_assoc]
          push_cast
          gcongr
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun t _ => (Lay.proof t).need_le_size (hbnd t) (hone t)

end Socket
