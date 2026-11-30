-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Derived.Ver
import Socket.Proofs.Priv.Stat

/-!
# P1.42 The derived-challenge bridge

`derivedBridge : derivedBridgeStatement hs`. Both experiments run `withVer hs P` (the prover,
then the verifier's queries):
* the annex's form has the output distribution of its eager variant (`twoImplE_out`), which is
  `hA` with the one-answer form's records forgotten (`hA_proj`);
* the one-answer form is `hB` with the annex's caches forgotten (`hB_proj`, the translation
  composed with the tuple oracle);
* `hA` and `hB` agree off `bad` (`run_agree_off_bad`, `hA_eq_hB`, `hA_inv`), so the two outputs
  are within `Pr[bad]` (VCV-io's `measureETVDist_map_le_prEvent_of_agree`), which is at most
  `(qH + n)·(qH + n + qG)/|Root|` (`badTotal`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket.Derived

variable {H Root I SubI Out : Type} [DecidableEq H] [DecidableEq Root] [DecidableEq I]
  [SampleableType Root] [SampleableType SubI] [Fintype I] [Inhabited SubI]

/-- **The bad event of the prover followed by the verifier.** -/
theorem badTotal [Fintype Root] (hs : Out → List H) (P : OracleComp (TwoSpec H Root I SubI) Out)
    (qH qG n : ℕ) (hr : IsQueryBoundP P (· matches .inl (.inr _)) qH)
    (hd : IsQueryBoundP P (· matches .inr _) qG) (hn : ∀ o, (hs o).length ≤ n) :
    Pr{let z ← (simulateQ hA (withVer hs P)).run BState.init}[z.2.bad = true] ≤
      ((qH + n) * (qH + n + qG) : ℝ≥0∞) / Fintype.card Root := by
  unfold withVer
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => z.2.bad = true) _
    (ε := ((n * (qH + qG + n) : ℕ) : ℝ≥0∞) / Fintype.card Root) fun z hz hzb => ?_).trans ?_
  · have hzb' : z.2.bad = false := by simpa using hzb
    have hI := binvP P BState.init binv_init rfl z hz hzb'
    have hL := seenP P qH qG BState.init hr hd z hz
    simp only [BState.init, List.length_nil, zero_add] at hL
    refine le_trans (le_of_eq ?_) ((badV (hs z.1) z.2 hI hzb').trans ?_)
    · simp [map_bind]
    · refine ENNReal.div_le_div_right ?_ _
      have := hn z.1
      exact_mod_cast Nat.mul_le_mul this (by omega)
  · refine (add_le_add (badP P qH qG BState.init hr hd rfl) le_rfl).trans ?_
    rw [ENNReal.div_add_div_same]
    refine ENNReal.div_le_div_right ?_ _
    rw [show ((qH : ℝ≥0∞) + n) * (qH + n + qG) = (((qH + n) * (qH + n + qG) : ℕ) : ℝ≥0∞) by
      push_cast; ring]
    norm_cast
    simp only [BState.init, List.length_nil, zero_add]
    nlinarith

end Socket.Derived

namespace Socket

open Derived

/-- **The derived-challenge bridge.** -/
theorem derivedBridge {H Root I SubI Out : Type} [DecidableEq H] [DecidableEq Root]
    [DecidableEq I] [Fintype I] [SampleableType Root] [SampleableType SubI] [Fintype Root]
    [Inhabited SubI] (hs : Out → List H) :
    derivedBridgeStatement (H := H) (Root := Root) (I := I) (SubI := SubI) hs := by
  intro P qH qG n hr hd hn
  let : MeasurableSpace (Out × List (Root × (I → SubI))) := ⊤
  rw [twoExp_eq, tupleExp_eq]
  have eA : (Prod.fst <$> (simulateQ twoImpl (withVer hs P)).run
      ((fun _ => none), (fun _ => none))) =ᵈ
      (Prod.fst <$> (simulateQ hA (withVer hs P)).run BState.init) := by
    have h2 : Prod.fst <$> (simulateQ hA (withVer hs P)).run BState.init =
        Prod.fst <$> (simulateQ twoImplE (withVer hs P)).run (projA BState.init) := by
      rw [← map_run_simulateQ_eq_of_query_map_eq hA twoImplE projA hA_proj, Functor.map_map]
      rfl
    rw [h2]
    exact (twoImplE_out _ _).symm
  have eB : Prod.fst <$> (simulateQ compImpl (withVer hs P)).run
      (((fun _ => none), (fun _ => none)), (fun _ => none)) =
      Prod.fst <$> (simulateQ hB (withVer hs P)).run BState.init := by
    have h2 : Prod.fst <$> (simulateQ hB (withVer hs P)).run BState.init =
        Prod.fst <$> (simulateQ compImpl (withVer hs P)).run (projB BState.init) := by
      rw [← map_run_simulateQ_eq_of_query_map_eq hB compImpl projB hB_proj, Functor.map_map]
      rfl
    exact h2.symm
  rw [eB, measureETVDist_congr eA EvalDistEq.rfl]
  have hagree := run_agree_off_bad hA hB (fun s => s.bad = true) BInv hA_absorb hB_absorb
    (fun t s hI _ => hA_eq_hB t s hI) (fun t s hI _ z hz hzb => hA_inv t s hI z hz hzb)
    (withVer hs P) BState.init binv_init (by simp [BState.init])
  refine (measureETVDist_map_le_prEvent_of_agree _ _ Prod.fst (fun z => z.2.bad = true) hagree
    ?_).trans (badTotal hs P qH qG n hr hd hn)
  have h := hagree (fun _ => True)
  simp only [true_and] at h
  rw [prEvent_not_eq_one_sub, prEvent_not_eq_one_sub] at h
  exact le_of_eq ((ENNReal.sub_right_inj ENNReal.one_ne_top (prEvent_le_one _)
    (prEvent_le_one _)).1 h).symm

end Socket
