-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree1.CostK

/-!
# P4.9 (XT₁) Tree extraction for one-round trees: the theorem

**`xtOneRound : xtOneRoundStatement S Lay ℓ`**, for the extractor `treeAlg S Lay q` (lift and
outputs in `Socket/Proofs/Tree1/Parts.lean`, cost in `Socket/Proofs/Tree1/CostK.lean`). Success,
as (X′): `ε` is the average over the eager tables of the accepted centres (Theorem A's
`avg_acc_eq`, `posRunFaithful`); on each table the loss is at most `(q + M)·Σ_t need_t/N`
(`treeTable_success`), which is at most `(q + M)·Σ_t κ_t` unless some `κ_t = 1`
(`need_div_le_kappa`); every output has `ok` and right witnesses (`treeAlg_good`). Cost:
`1 + (q + M)·Σ_t (K′_t − 1)` (`treeAlg_costK'`).

**`treeAlgSound : treeAlgSoundStatement S Lay ℓ`**: `treeAlg_good`.
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(XT₁) Tree extraction for one-round trees.** -/
theorem xtOneRound (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) (ℓ : ℕ) : xtOneRoundStatement S Lay ℓ := by
  intro hone hcons hbnd q Pv hPv
  choose e he using fun t => (Lay.proof t).entry_exists (hbnd t)
  choose ell hneed hself hcard hellℓ using fun t => (Lay.proof t).slot_facts (hbnd t)
  refine ⟨?_, ?_⟩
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
            exact ⟨o, ws, hr1, treeAlg_good S Lay hone hcons hbnd Pv q hr hr1⟩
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
  · exact treeAlg_costK' S Lay hone hbnd Pv q

/-- **(S′_T₁) Soundness of the outputs for one-round trees.** -/
theorem treeAlgSound (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) (ℓ : ℕ) : treeAlgSoundStatement S Lay ℓ :=
  fun hone hcons hbnd q Pv _ _ _ hr => treeAlg_good S Lay hone hcons hbnd Pv q hr rfl

end Socket
