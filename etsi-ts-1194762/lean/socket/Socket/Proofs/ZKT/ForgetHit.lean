-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZKT.Forget

/-!
# P3.13 (S3′_T) A fresh attempt: the oracle's continuation against the forgetting one

For a fresh attempt's outcome (`freshOut σ c a`: the attempt at challenges `c`, its inputs
recorded), the real continuation (`contR`) and the forgetting one (`contFq`), each with the bad
flag (`augR`, `augF`; `augM` takes the forgetting continuation on a bad outcome):
* `aug_tv`: off the bad event (no round input cached in `σ`), they agree on a proof (the
  programmed cache is the recorded one, `progAll_eq_updAll`), and on abort they differ only when a
  later run from `σ` queries a round input (`hidden_cache`): at most `hitP`;
* `hit_le`: a run with at most `N` queries hits a round input of the attempt at `c` with
  probability at most `N·Σ_r β_r` (`RoundPredictable`; the run does not depend on the attempt).
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]
variable {μ : ℕ} {Stmt Wit Resp Proof : Type} {Pre : Fin μ → Type}
  (rp : RoundProver μ Stmt Wit Pre Chal Resp Proof) (hin : (r : Fin μ) → Stmt → Pre r → H)
  (s : Stmt) (w : Wit)

/-- A fresh attempt's outcome at challenges `c`: its inputs recorded in the cache. -/
def freshOut (σ : Cache H Chal) (c : Fin μ → Chal) (a : ((r : Fin μ) → Pre r) × Option Resp) :
    Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal :=
  ((), (fun r => (a.1 r, c r)), a.2, updAll (fun r => hin r s) σ a.1 c)

open Classical in
/-- The real continuation, with the bad flag. -/
noncomputable def augR (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (σ : Cache H Chal) (q : Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal) :
    ProbComp (Bool × Bool) :=
  (fun b => (decide (badT hin s σ q), b)) <$> contR rp hin s w G n q

open Classical in
/-- The forgetting continuation, with the bad flag. -/
noncomputable def augF (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (σ : Cache H Chal) (q : Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal) :
    ProbComp (Bool × Bool) :=
  (fun b => (decide (badT hin s σ q), b)) <$> contFq rp hin s w G n σ q

open Classical in
/-- The real continuation off the bad event, the forgetting one on it. -/
noncomputable def augM (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (σ : Cache H Chal) (q : Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal) :
    ProbComp (Bool × Bool) :=
  if badT hin s σ q then augF rp hin s w G n σ q else augR rp hin s w G n σ q

/-- A later run from `σ` queries one of the round inputs `xs`, uncached in `σ`. -/
noncomputable def hitP (GG : OracleComp (unifSpec + (H →ₒ Chal)) Bool) (σ : Cache H Chal)
    (xs : (r : Fin μ) → Pre r) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ roImpl GG).run σ}[∃ r, (z.2 (hin r s (xs r))).isSome ∧
    σ (hin r s (xs r)) = none]

open Classical in
/-- **One fresh outcome**: the two continuations differ only by a later hit after an abort. -/
theorem aug_tv (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (hinj : Function.Injective (fun p : (r : Fin μ) × Pre r => hin p.1 s p.2))
    (σ : Cache H Chal) (c : Fin μ → Chal) (a : ((r : Fin μ) → Pre r) × Option Resp) :
    letI : MeasurableSpace (Bool × Bool) := ⊤
    measureETVDist (augM rp hin s w G n σ (freshOut hin s σ c a))
      (augF rp hin s w G n σ (freshOut hin s σ c a)) ≤
      if badT hin s σ (freshOut hin s σ c a) then 0 else
        match a.2 with
        | some _ => 0
        | none => hitP hin s (rp.fsRun hin s w n >>= G) σ a.1 := by
  let : MeasurableSpace (Bool × Bool) := ⊤
  let : MeasurableSpace Bool := ⊤
  by_cases hb : badT hin s σ (freshOut hin s σ c a)
  · simp only [augM, hb, ↓reduceIte, measureETVDist_self]
    exact le_rfl
  · simp only [augM, hb, ↓reduceIte, augR, augF]
    refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ?_
    have hfr : ∀ r, σ (hin r s (a.1 r)) = none := fun r => by
      by_contra h
      exact hb ⟨r, Option.isSome_iff_ne_none.2 h⟩
    rcases a with ⟨xs, _ | z⟩
    · -- an abort: the recorded entries are hidden
      simp only [contR, contFq, freshOut, Option.map_none, postT, contF, eRealT]
      refine (hidden_cache _ σ _ fun x hx => updAll_of_ne _ _ _ _ x fun r e => ?_).trans ?_
      · rw [← e, hfr r] at hx
        cases hx
      · refine prEvent_mono _ _ _ fun z ⟨x, h1, h2, h3⟩ => ?_
        rcases updAll_isSome _ _ _ _ x h2 with h4 | ⟨r, rfl⟩
        · rw [h3] at h4; cases h4
        · exact ⟨r, h1, h3⟩
    · -- a proof: the programmed cache is the recorded one
      have e : progAll (fun r => hin r s) σ (fun r => (xs r, c r)) =
          updAll (fun r => hin r s) σ xs c :=
        progAll_eq_updAll (fun r => hin r s) hinj σ _ hfr
      simp only [contR, contFq, freshOut, Option.map_some, postT, contF, e,
        measureETVDist_self]
      exact zero_le

/-- **A run with at most `N` queries hits a round input with probability `≤ N·Σ_r β_r`.** -/
theorem hit_le (GG : OracleComp (unifSpec + (H →ₒ Chal)) Bool) (N : ℕ)
    (hGG : IsQueryBoundP GG (· matches .inr _) N) (σ : Cache H Chal)
    (hinj : ∀ r, Function.Injective (hin r s)) {β : Fin μ → ℝ≥0∞}
    (hrp : ∀ c r x, Pr{let y ← rp.attemptAt s w c}[y.1 r = x] ≤ β r) (c : Fin μ → Chal) :
    letI : MeasurableSpace (((r : Fin μ) → Pre r) × Option Resp) := ⊤
    ∫⁻ a, hitP hin s GG σ a.1 ∂𝒟[rp.attemptAt s w c] ≤ N * ∑ r, β r := by
  classical
  let : MeasurableSpace (((r : Fin μ) → Pre r) × Option Resp) := ⊤
  let : MeasurableSpace (Bool × Cache H Chal) := ⊤
  let φ : ((r : Fin μ) → Pre r) × Option Resp → Bool × Cache H Chal → Prop := fun a z =>
    ∃ r, (z.2 (hin r s (a.1 r))).isSome ∧ σ (hin r s (a.1 r)) = none
  have e1 : ∫⁻ a, hitP hin s GG σ a.1 ∂𝒟[rp.attemptAt s w c] =
      Pr{let p ← (rp.attemptAt s w c >>= fun a =>
        (fun z => (a, z)) <$> (simulateQ roImpl GG).run σ)}[φ p.1 p.2] := by
    rw [prEvent_bind_eq_lintegral_of_discrete]
    refine lintegral_congr fun a => ?_
    rw [prEvent_map]
    rfl
  have e2 : Pr{let p ← (rp.attemptAt s w c >>= fun a =>
        (fun z => (a, z)) <$> (simulateQ roImpl GG).run σ)}[φ p.1 p.2] =
      Pr{let p ← ((simulateQ roImpl GG).run σ >>= fun z =>
        (fun a => (a, z)) <$> rp.attemptAt s w c)}[φ p.1 p.2] := by
    simp only [map_bind, Functor.map_map]
    exact prEvent_bind_map_swap _ _ φ
  rw [e1, e2, prEvent_bind_eq_lintegral_of_discrete]
  calc _ ≤ ∫⁻ _z, (N : ℝ≥0∞) * ∑ r, β r ∂𝒟[(simulateQ roImpl GG).run σ] := by
        refine lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ fun z hz => ?_)
        obtain ⟨l, hl, hm⟩ := roImpl_new GG N σ hGG z hz
        rw [prEvent_map]
        calc _ ≤ Pr{let a ← rp.attemptAt s w c}[∃ r ∈ Finset.univ, hin r s (a.1 r) ∈ l] :=
              prEvent_mono _ _ _ fun a ⟨r, h1, h2⟩ => ⟨r, Finset.mem_univ _, by
                rcases hm _ h1 with e | e
                · rw [h2] at e; cases e
                · exact e⟩
          _ ≤ ∑ r, Pr{let a ← rp.attemptAt s w c}[hin r s (a.1 r) ∈ l] :=
              prEvent_exists_finset_le _ _ _
          _ ≤ ∑ r, (l.length : ℝ≥0∞) * β r := Finset.sum_le_sum fun r _ =>
              list_mem_le _ (fun a : ((r : Fin μ) → Pre r) × Option Resp => a.1 r) (hin r s)
                (hinj r) (hrp c r) l
          _ ≤ (N : ℝ≥0∞) * ∑ r, β r := by
              rw [← Finset.mul_sum]
              gcongr
    _ ≤ _ := by
        rw [lintegral_const]
        exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

end Socket
