-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9FirstAcceptingCenter
import Socket.Proofs.Unforge.Bad

/-! # Counted first-accepting regression checks

The single-slot table reports its first answer and its position. The checks
exercise `algWithCenter` through the real counted lookup handler. The last
check uses the prover with a prior cache, including on rejected runs.
-/

open OracleComp OracleSpec Rewinding Star
namespace Socket.FirstAccepting.Checks

variable {C : Type}

private def setting (check : C → Bool) :
    StarSetting 1 (fun _ => Unit) (fun _ => C) (fun _ => Unit) Unit C C where
  fs _ := ⟨fun _ => check, fun _ _ => (), fun _ proof => proof⟩
  stmt _ _ := ()
  proof _ := id
  hashIn _ _ _ := ()
  hashIn_inj _ _ _ _ _ _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  ok _ := true

private def row (c : Fin 2 → C) : RunOut 1 1 C := ⟨c 0, fun _ => some 0⟩

variable [DecidableEq C] [Fintype C] [SampleableType C]

private noncomputable def run (check : C → Bool) (slot : PairSlot C) :=
  (simulateQ (coins (S := ℕ) + counted row) (algWithCenter (setting check) (fun _ => slot) 1)).run 0

omit [Fintype C] [SampleableType C] in
private theorem accepts (check : C → Bool) (c : Fin 2 → C) :
    accRun (setting check) c (row c) = check (c 0) := by
  simp [accRun, goodAt, row, setting, CompactFS.accepts, List.finRange_succ]

/-- Every rejected first answer is returned unchanged and charged one lookup. -/
theorem rejection (slot : PairSlot C) :
    run (fun _ => false) slot =
      (fun c => ((c 0, none), 1)) <$> ($ᵗ (Fin 2 → C) : ProbComp _) := by
  erw [run, run_algWithCenter (m := 1) _ _ 1 row, map_eq_bind_pure_comp]
  refine bind_congr fun c => ?_
  rw [rounds, accepts]
  simp [finish, row]

/-- An accepted singleton challenge has no alternative. The initial lookup survives. -/
theorem singleton (slot : PairSlot (Fin 1)) :
    run (fun _ => true) slot =
      (fun c => ((c 0, none), 1)) <$> ($ᵗ (Fin 2 → Fin 1) : ProbComp _) := by
  erw [run, run_algWithCenter (m := 1) _ _ 1 row, map_eq_bind_pure_comp]
  refine bind_congr fun c => ?_
  have empty : pool (c 0) = [] := by
    have length := length_pool_add_one (c 0)
    rw [Fintype.card_fin] at length
    exact List.length_eq_zero_iff.mp (by omega)
  rw [rounds, accepts, ite_eq_left rfl, run_untilFail_succ, roundAt]
  simp only [row, poolRound_counted, empty]
  simp [finish]

omit [DecidableEq C] [Fintype C] [SampleableType C] in
private theorem draw_one (g : C → Bool) (xs : List C) (x : C) (hx : x ∈ xs)
    (stop : g x = true ∨ xs = [x]) : [x] ∈ support (ProbComp.drawUntil g 1 xs) := by
  cases xs with
  | nil => simp at hx
  | cons y ys =>
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
    refine (ProbComp.mem_support_drawUntil_cons_iff g 0 y ys).mpr ⟨i, ?_, ?_⟩
    · simp [← List.get_eq_getElem, hi]
    · rcases stop with good | last
      · simp [← List.get_eq_getElem, hi, good]
      · cases last
        simp

/-- The selected one-draw path through `poolRound_counted`. The draw consumes
one lookup even if it is later discarded by the compatibility filter. -/
private theorem one_alternative (check : C → Bool) (slot : PairSlot C) (c : Fin 2 → C) (x : C)
    (base : check (c 0) = true) (different : x ≠ c 0)
    (stop : check x = true ∨ pool (c 0) = [x]) :
    ((c 0, if check x = true ∧ slot.compat (c 0) x = true then some (c 0, fun _ => x) else none), 2)
      ∈ support (run check slot) := by
  erw [run, run_algWithCenter (m := 1) _ _ 1 row, mem_support_bind_iff]
  refine ⟨c, by simp, ?_⟩
  rw [rounds, accepts, ite_eq_left base, run_untilFail_succ, roundAt]
  have idx : (row c).idx 0 = some 0 := rfl
  rw [idx]
  simp only [poolRound_counted, bind_map_left, bind_assoc, mem_support_bind_iff]
  refine ⟨[x], draw_one _ _ _ (mem_pool.mpr different) (stop.imp_left fun h => ?_), ?_⟩
  · simp [goodX, witness, verRun, setting, row, CompactFS.accepts, h]
  · by_cases localOK : check x = true
    · by_cases compatible : slot.compat (c 0) x = true <;>
        simp [witness, row, verRun, CompactFS.accepts, setting, localOK, untilFail, finish,
          keep, List.finRange_succ, compatible, algOut]
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      rfl
    · simp [witness, row, verRun, CompactFS.accepts, setting, localOK, finish]

/-- Only the centre passes locally. The sole distinct answer fails, and
the experiment returns the original with both runs charged. -/
theorem exhausted :
    (((0 : Fin 2), none), 2) ∈ support (run (fun x => decide (x = 0)) (slot1 id 1)) := by
  have one : pool (0 : Fin 2) = [1] := by
    have length := length_pool_add_one (0 : Fin 2)
    rw [Fintype.card_fin] at length
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (show (pool (0 : Fin 2)).length = 1 by omega)
    have mem : (1 : Fin 2) ∈ pool 0 := mem_pool.mpr (by decide)
    rw [hx, List.mem_singleton] at mem
    rw [hx, mem]
  exact one_alternative (fun x : Fin 2 => decide (x = 0)) (slot1 id 1) (fun _ => 0) 1
    rfl (by decide) (Or.inr one)

/-- With one possible sibling, it is returned at cost two if it verifies and is compatible. -/
theorem singleton_pool_success :
    (((0 : Fin 2), some (0, fun _ => 1)), 2) ∈ support (run (fun _ => true) (slot1 id 1)) := by
  exact one_alternative (fun _ : Fin 2 => true) (slot1 id 1) (fun _ => 0) 1
    rfl (by decide) (Or.inl rfl)

/-- Both distinct children pass locally. Drawing 1 first rejects after two
runs even though 2 would be compatible. Drawing 2 first returns its proof. -/
theorem incompatible_first :
    let slot := slot1 (fun x : Fin 3 => x.val / 2) 2
    let game := run (fun _ => true) slot
    slot.compat 0 1 = false ∧ slot.compat 0 2 = true ∧
      ((0, none), 2) ∈ support game ∧ ((0, some (0, fun _ => 2)), 2) ∈ support game := by
  intro slot game
  exact ⟨rfl, rfl,
    one_alternative _ slot (fun _ => 0) 1 rfl (by decide) (Or.inl rfl),
    one_alternative _ slot (fun _ => 0) 2 rfl (by decide) (Or.inl rfl)⟩

/-- A phase-one hit spends zero fresh prover queries, fixes the retained
output, and is still a nonce hit at this verifier address. -/
theorem prior_cache_hit (v : Fin 3) :
    let σ : Cache Unit (Fin 3) := fun _ => some v
    let ask : OracleComp (ProverSpec Unit (Fin 3)) (Fin 3) :=
      liftM ((ProverSpec Unit (Fin 3)).query (.inr ()))
    let S := setting (fun _ : Fin 3 => true)
    simulateQ (cacheFirst σ) ask = pure v ∧
      ((fun z => z.1.1) <$> extractWithCenter S (fun _ => slot1 id 1) 0
        (simulateQ (cacheFirst σ) ask)) =ᵈ (pure v : ProbComp _) ∧
      NonceHit S (fun _ s n => s = n) σ () := by
  intro σ ask S
  have hit : simulateQ (cacheFirst σ) ask = pure v := by
    rw [show ask = _ from rfl, simulateQ_spec_query]
    rfl
  refine ⟨hit, ?_, 0, (), rfl, (), (), rfl, rfl⟩
  have h := extractWithCenter_phase2 S (fun _ => slot1 id 1) σ ask 0
    (by rw [hit]; exact isQueryBoundP_pure _ _ _)
  simpa only [ask, simulateQ_spec_query, roImpl, roStep, σ, StateT.run_bind,
    StateT.run_get, pure_bind, StateT.run_pure, map_pure] using h

end Socket.FirstAccepting.Checks
