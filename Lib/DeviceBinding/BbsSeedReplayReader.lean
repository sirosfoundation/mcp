-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryBbsCollisionReads

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

/-- Replay the original deterministic client with exactly one public SHA answer replaced. -/
def replaceBbsCell (key : ByteArray) (word : BindingDigest) : QueryImpl RawSHA (OracleComp RawSHA) :=
  fun k => if k = key then pure word else RawSHA.query k

private theorem run_replace {A : Type} (P : OracleComp RawSHA A) (key : ByteArray)
    (word : BindingDigest) (table : ByteArray → BindingDigest) :
    run (simulateQ (replaceBbsCell key word) P) table =
      run P (Function.update table key word) := by
  induction P using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind k next ih =>
    by_cases h : k = key
    · subst k
      simpa [run, replaceBbsCell, simulateQ_bind, simulateQ_spec_query] using ih word
    · simpa [run, replaceBbsCell, simulateQ_bind, simulateQ_spec_query, h] using ih (table k)

private theorem replace_budget {A : Type} (P : OracleComp RawSHA A) (key : ByteArray)
    (word : BindingDigest) (q : Nat) (h : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP (simulateQ (replaceBbsCell key word) P) (fun _ => True) q := by
  induction P using OracleComp.inductionOn generalizing q with
  | pure a => simp
  | query_bind k next ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have pos := h.1.resolve_left (by simp)
    simp only [simulateQ_bind, simulateQ_spec_query, replaceBbsCell]
    split
    · simp only [pure_bind]
      exact (ih _ _ (h.2 _)).mono (by simp)
    · rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr pos, fun w => ih _ _ (h.2 w)⟩

/-- Two passes on the same private tape. Only the original seed lookup used to locate
the replay cell is additional. Both resulting payloads can then be checked on the original SHA. -/
def bbsTrialPayloads {A : Type} (P : OracleComp RawSHA A) (payload : A → ByteArray)
    (word : BindingDigest) : OracleComp RawSHA (ByteArray × ByteArray) := do
  let original ← P
  let p := payload original
  let seed ← RawSHA.query (b0Key p bbsTag)
  let replay ← simulateQ (replaceBbsCell (blockKey seed.val 1 bbsTag) word) P
  pure (p, payload replay)

theorem bbsTrialPayloads_budget {A : Type} (P : OracleComp RawSHA A) (payload : A → ByteArray)
    (word : BindingDigest) (q : Nat) (h : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP (bbsTrialPayloads P payload word) (fun _ => True) (2*q+1) := by
  rw [show 2*q+1 = q + (1 + (q + 0)) by omega]
  exact isQueryBoundP_bind h fun _ _ =>
    isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)) fun _ _ =>
    isQueryBoundP_bind (replace_budget P _ word q h) fun _ _ => isQueryBoundP_pure _ _ 0

/-- Use a deterministic byte client against the SHA side of the public random oracle. -/
def publicBbsReader {A : Type} (P : OracleComp RawSHA A) : OracleComp Raw A :=
  simulateQ (fun k => raw k) P

theorem publicBbsReader_budget {A : Type} (P : OracleComp RawSHA A) (q : Nat)
    (h : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP (publicBbsReader P) rawShaQuery q := by
  induction P using OracleComp.inductionOn generalizing q with
  | pure a => simp [publicBbsReader]
  | query_bind k next ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [publicBbsReader, simulateQ_bind, simulateQ_spec_query, raw, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inr (h.1.resolve_left (by simp)), fun w => ih _ _ (h.2 w)⟩

/-- A fixed trial uses at most two passes and three further raw SHA lookups, including
the two collision checks. The client and replacement word are fixed before the public table. -/
theorem bbsTrial_collision_le {A : Type} (P : OracleComp RawSHA A) (payload : A → ByteArray)
    (word : BindingDigest) (q : Nat) (budget : IsQueryBoundP P (fun _ => True) q) :
    Pr{let z ← runPublic (compareBbsSeeds (publicBbsReader (bbsTrialPayloads P payload word))) (fun _ => none)}[
      z.1.1.1 ≠ z.1.1.2 ∧ z.1.2.1 = z.1.2.2] ≤
      (((2*q+3) * ((2*q+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹) :=
  comparedBbsSeeds_collision_le _ _ (publicBbsReader_budget _ _ (bbsTrialPayloads_budget P payload word q budget))

private theorem seed_original (table : ByteArray → BindingDigest) (s : SeedTable) (p : ByteArray) :
    joinFirst table bbsTag s (b0Key p bbsTag) = table (b0Key p bbsTag) := by
  cases h : readFirst bbsTag (b0Key p bbsTag) with
  | none => simp [joinFirst,h]
  | some d => exact (b0Key_ne_blockKey p bbsTag d.val 1 ((readFirst_spec _ _ _).mp h)).elim

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps
local notation "Joint" => World limbs cfg.reps × SeedTable → PhysicalReport Obs Obs

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem bbsTrialPayloads_registered (fits : limbs * cfg.reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (G : Joint) (P : OracleComp RawSHA (PhysicalReport Obs Obs))
    (law : ∀ w s, run P (sha (bbsOutside outside s) w) = G (w,s))
    (w : World limbs cfg.reps) (s : SeedTable) (word : BindingDigest) :
    run (bbsTrialPayloads P (fun r => bbsPayload pg v r.1.1.1.output) word) (sha (bbsOutside outside s) w) =
      (bbsPayload pg v (G (w,s)).1.1.1.output, bbsPayload pg v (bbsReplay pg v outside G w s word).output) := by
  let table := sha (bbsOutside outside s) w
  let seed := bbsSeedOf pg v outside w (G (w,s))
  have read : table (b0Key (bbsPayload pg v (G (w,s)).1.1.1.output) bbsTag) = seed := by
    dsimp [table, seed, bbsSeedOf]
    rw [sha_bbsOutside fits, seed_original]
  have changeTable : Function.update table (blockKey seed.val 1 bbsTag) word =
      sha (bbsOutside outside (Function.update s seed word)) w := by
    dsimp [table]
    rw [sha_bbsOutside fits, sha_bbsOutside fits, join_update]
  simp only [bbsTrialPayloads, run, simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
  let get := fun r : PhysicalReport Obs Obs => bbsPayload pg v r.1.1.1.output
  change (get (run P table), get (run (simulateQ (replaceBbsCell
    (blockKey (table (b0Key (get (run P table)) bbsTag)).val 1 bbsTag) word) P) table)) = _
  dsimp only [get]
  rw [show run P table = G (w,s) from law w s, read, run_replace, changeTable, law]
  rfl

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- A collision selected by the registered search occurs in some actual budgeted
trial on its retained original. This is a pointwise inclusion for fixed outside tables. -/
theorem selectedBbsCollision_in_trials (fits : limbs * cfg.reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (score : Obs × SigningLog → Bool)
    (G : Joint) (P : OracleComp RawSHA (PhysicalReport Obs Obs))
    (law : ∀ w s, run P (sha (bbsOutside outside s) w) = G (w,s))
    (w : World limbs cfg.reps) (s : SeedTable) {V : Nat} (ys : Fin V → BindingDigest)
    (bad : BbsB0Collision pg v outside score G w s ys) :
    ∃ i : Fin V,
      let table := sha (bbsOutside outside s) w
      let pair := run (bbsTrialPayloads P (fun r => bbsPayload pg v r.1.1.1.output) (ys i)) table
      pair.1 ≠ pair.2 ∧ table (b0Key pair.1 bbsTag) = table (b0Key pair.2 bbsTag) := by
  obtain ⟨word, found, different, same⟩ := bad
  have member : word ∈ List.ofFn ys := List.mem_of_find?_eq_some found
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp member
  refine ⟨i, ?_⟩
  dsimp only
  rw [bbsTrialPayloads_registered pg v fits outside G P law w s, hi]
  simp only [sha_bbsOutside fits, seed_original]
  exact ⟨Ne.symm different, same.symm⟩

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
