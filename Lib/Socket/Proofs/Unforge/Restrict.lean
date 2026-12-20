-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Extraction

/-!
# P1.15 Step 2 of (U): extraction restricted to winning outputs

`restrictS S W` is the setting `S` whose acceptance also requires `W` of the output (in (U), `W`
is the win condition). Its positional run is `S`'s, so the socket extractor of `S` is used
unchanged; only the base acceptance of the analysis is stricter.

* `prEvent_compatTable_and`: the compatible star algorithm succeeds with a base satisfying `w`
  exactly as often as the algorithm whose acceptance is `acc && w` succeeds.
* **`socketExtractionW`**: `Pr[starVerifyRun (restrictS S W) P] − d(q+m)·ℓ/N ≤
  Pr[the socket extractor of S returns (o, π₂) with ok o, W o and compatible pairs]`.
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

open Classical in
/-- `S` with acceptance restricted by `W`. -/
noncomputable def restrictS (S : StarSetting m Stmt Proof Commit H Chal Out) (W : Out → Prop) :
    StarSetting m Stmt Proof Commit H Chal Out :=
  { S with ok := fun o => S.ok o && decide (W o) }

section table

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] {P m' : ℕ}
  {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
  (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)
  (compat : Fin m' → Chal → Chal → Bool)

/-- Success with a base satisfying `w`. -/
theorem prEvent_compatTable_and (w : (Fin P → Chal) → α → Bool) :
    Pr{let r ← compatTable T acc idx ver compat}[∃ c outs, r.1 = some (c, outs) ∧
      w c (T c) = true] =
      Pr{let r ← compatTable T (fun c a => acc c a && w c a) idx ver compat}[r.1.isSome] := by
  classical
  rw [prEvent_compatTable_isSome]
  have h1 : Pr{let r ← compatTable T acc idx ver compat}[∃ c outs, r.1 = some (c, outs) ∧
      w c (T c) = true] = prEvent ((fun z => ∃ c outs, (z.1.map fun r =>
        (r.1, fun i => (r.2.2 i).2)) = some (c, outs) ∧ w c (T c) = true) <$>
          (simulateQ (coins (S := ℕ) + counted T) (compatCore acc idx ver compat)).run 0) := by
    simp [compatTable, Functor.map_map]
  rw [h1, run_compatCore, prEvent_bind_eq_sum_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  congr 1
  by_cases hacc : acc c (T c) = true
  · simp only [hacc, ↓reduceIte, Functor.map_map, Bool.true_and]
    have hsupp : ∀ y ∈ support ((simulateQ (coins (S := ℕ) + counted T)
        (untilFail (roundAt idx (verB idx ver compat c (T c)) c (T c)))).run 1),
        (∃ c' outs, (Option.map (fun r => (r.1, fun i => (r.2.2 i).2))
          (Option.map (fun rs => (c, T c, rs)) y.1)) = some (c', outs) ∧ w c' (T c') = true) ↔
          (w c (T c) = true ∧
            ∀ i, roundOk T idx (verB idx ver compat c (T c)) c (T c) i = true) := by
      intro y hy
      have hiff := untilFail_isSome T _ (roundOk T idx (verB idx ver compat c (T c)) c (T c))
        (fun i s z hz => roundAt_isSome T idx _ c (T c) i s hz) 1 y hy
      cases hy1 : y.1 with
      | none =>
          rw [hy1] at hiff
          simp only [Option.map_none, reduceCtorEq, false_and, exists_false, false_iff]
          rintro ⟨-, hall⟩
          simp [hall] at hiff
      | some rs =>
          rw [hy1] at hiff
          simp only [Option.isSome_some] at hiff
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨c', outs, ⟨rfl, -⟩, hw⟩
            exact ⟨hw, by simpa [List.all_eq_true] using hiff⟩
          · rintro ⟨hw, -⟩
            exact ⟨c, _, ⟨rfl, rfl⟩, hw⟩
    rw [prEvent_congr_of_support _ _ _ hsupp, prEvent_const_map]
  · simp only [hacc, Bool.false_eq_true, ↓reduceIte, Bool.false_and, false_and, map_pure]
    rw [prEvent_pure_prop]
    simp

end table

variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

omit [DecidableEq H] [Fintype Chal] [Inhabited Chal] [SampleableType Chal] in
open Classical in
theorem accRun_restrict (S : StarSetting m Stmt Proof Commit H Chal Out) (W : Out → Prop) {q : ℕ}
    (c : Fin (q + m) → Chal) (r : RunOut m q Out) :
    accRun (restrictS S W) c r = (accRun S c r && decide (W r.out)) := by
  change ((S.ok r.out && decide (W r.out)) && _) = ((S.ok r.out && _) && decide (W r.out))
  exact Bool.and_right_comm _ _ _

omit [DecidableEq H] [Inhabited Chal] in
open Classical in
/-- The compatible star algorithm of `S` on one table returns a base satisfying `W` at least as
often as `restrictS S W` is accepted, less `d(q+m)ℓ/N`. -/
theorem ctableRun_successW (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) {ℓ : ℕ} (hκ : ∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ)
    (W : Out → Prop) (q : ℕ) (F : (Fin (q + m) → Chal) → RunOut m q Out) {d : ℕ}
    (hF : PosMult F (fun i r => r.idx i) d) :
    Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun (restrictS S W) c (F c) = true] -
        (d * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← outMap S <$> ctableRun S (fun i => (κ i).compat) q F}[∃ o π₂,
        r.1 = some (o, π₂) ∧ W o] := by
  have h := compatTable_success F (accRun (restrictS S W)) (fun i r => r.idx i) (verRun S)
    (fun i => (κ i).compat) ℓ (compat_bounds hκ) (accRun_hT (restrictS S W) F) hF
  have hacc : accRun (restrictS S W) (q := q) = fun c a => accRun S c a && decide (W a.out) := by
    funext c a
    exact accRun_restrict S W c a
  have e : Pr{let r ← (compatTable F (accRun (restrictS S W)) (fun i r => r.idx i) (verRun S)
        (fun i => (κ i).compat))}[r.1.isSome] =
      Pr{let r ← outMap S <$> ctableRun S (fun i => (κ i).compat) q F}[∃ o π₂,
        r.1 = some (o, π₂) ∧ W o] := by
    rw [hacc, ← prEvent_compatTable_and, compatTable_eq]
    simp only [Functor.map_map]
    refine prEvent_congr_of_support _ _ _ fun z hz => ?_
    cases hz1 : z.1 with
    | none => simp [outMap, hz1]
    | some r =>
      obtain ⟨c, b, rs⟩ := r
      obtain ⟨rfl, -⟩ := run_compatCore_shape F _ _ _ _ hz hz1
      simp [outMap, algOut, hz1]
  rw [← e]
  simpa only [Nat.cast_add] using h

omit [DecidableEq H] in
open Classical in
/-- **Extraction restricted to `W`.** -/
theorem socketExtractionW (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) {d ℓ : ℕ} (hd : HashMult S d)
    (hκ : ∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ) (W : Out → Prop) [DecidableEq H]
    (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ) (hP : IsQueryBoundP P (· matches .inr _) q) :
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun (restrictS S W) P}[b = true] -
        (d * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← socketExtractor S (fun i => (κ i).compat) P q}[∃ o π₂, r.1 = some (o, π₂) ∧
        S.ok o = true ∧ W o ∧ CompatPairs S κ o π₂] := by
  let : MeasurableSpace ((Fin (q + m) → Chal) → RunOut m q Out) := ⊤
  have hε := posRunFaithful (restrictS S W) P q hP
  have hpos : posRun (restrictS S W) P q = posRun S P q := rfl
  calc _ = (∫⁻ F, Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun (restrictS S W) c (F c) = true]
          ∂𝒟[fixedTape.eagerTable (posRun S P q)]) -
          (d * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal := by
        rw [← hpos, avg_acc_eq (restrictS S W) P q, hε]
    _ ≤ ∫⁻ F, (Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun (restrictS S W) c (F c) = true] -
          (d * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal)
          ∂𝒟[fixedTape.eagerTable (posRun S P q)] :=
        lintegral_sub_le _ _ _
    _ ≤ ∫⁻ F, Pr{let r ← outMap S <$> ctableRun S (fun i => (κ i).compat) q F}[∃ o π₂,
          r.1 = some (o, π₂) ∧ W o] ∂𝒟[fixedTape.eagerTable (posRun S P q)] :=
        lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ fun F hF =>
          ctableRun_successW S κ hκ W q F (eagerTablePosMult S d hd P q F hF))
    _ = Pr{let r ← socketExtractor S (fun i => (κ i).compat) P q}[∃ o π₂, r.1 = some (o, π₂) ∧
          W o] := by
        rw [(socketExtractor_evalDistEq S _ P q).prEvent_eq, prEvent_bind_eq_lintegral_of_discrete]
    _ ≤ _ := by
        refine prEvent_mono_of_support _ _ _ fun r hr hw => ?_
        obtain ⟨o, π₂, hr1, hwo⟩ := hw
        have hmem : (some (o, π₂), r.2) ∈
            support (socketExtractor S (fun i => (κ i).compat) P q) := by
          rw [← hr1]; exact hr
        obtain ⟨hok, hpairs⟩ := socketExtractorSound S κ P q o π₂ r.2 hmem
        exact ⟨o, π₂, hr1, hok, hwo, hpairs⟩

end Socket
