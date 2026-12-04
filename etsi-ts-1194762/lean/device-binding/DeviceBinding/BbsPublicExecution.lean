-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsPublicTableLaw
import DeviceBinding.BbsSeedReplayReader
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery
import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd AuxiliaryTransfer AuxiliaryXmd ShakeFork ENNReal

/-- Only the outside coordinates in this finite footprint are sampled. The BBS
and device replay coordinates are drawn in full as in the registered experiment. -/
abbrev BbsWorldDraw (limbs reps : Nat) (keys : Finset ByteArray) :=
  (World limbs reps × SeedTable) × (↥keys → BindingDigest)

def bbsPublicFunction {limbs reps : Nat} {keys : Finset ByteArray} (z : BbsWorldDraw limbs reps keys) :
    ByteArray → BindingDigest :=
  sha (bbsOutside (fun x => if h : x ∈ keys then z.2 ⟨x,h⟩ else 0) z.1.2) z.1.1

private theorem forward_public {A : Type} (P : OracleComp RawSHA A) :
    simulateQ PublicDigestSpec.romImpl (publicBbsReader P) =
      simulateQ (randomOracle (spec := RawSHA)) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind key next ih =>
    simp only [publicBbsReader, simulateQ_bind, simulateQ_spec_query, raw] at *
    exact bind_congr fun d => ih d

/-- Output law for the complete adaptive byte reader, including cache hits. The footprint
can contain any additional verifier or replay addresses without changing this law. -/
theorem bbsPublicExecution {A : Type} {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (P : OracleComp RawSHA A) (keys : Finset ByteArray) (covers : AllQueriesSatisfy P (· ∈ keys)) :
    (fun z : BbsWorldDraw limbs reps keys => run P (bbsPublicFunction z)) <$>
        ($ᵗ (BbsWorldDraw limbs reps keys)) =ᵈ
      Prod.fst <$> runPublic (publicBbsReader P) (fun _ => none) := by
  classical
  let small := restrictQueries keys P covers
  let observe := fun g : ↥keys → BindingDigest => evalWithAnswerFn (QueryImpl.ofFn g) small
  have matched (z : BbsWorldDraw limbs reps keys) :
      observe (fun k : ↥keys => bbsPublicFunction z k.val) = run P (bbsPublicFunction z) :=
    evalWithAnswerFn_restrictQueries keys P covers (bbsPublicFunction z)
  have joined := (bbsPublicTable_uniform fits keys).map observe
  rw [Functor.map_map] at joined
  have lhs : (fun z : BbsWorldDraw limbs reps keys => run P (bbsPublicFunction z)) =
      (fun z => observe (fun k : ↥keys => bbsPublicFunction z k.val)) := funext fun z => (matched z).symm
  rw [lhs]
  refine joined.trans ?_
  have restricted : (simulateQ randomOracle small).run' ∅ =
      (simulateQ randomOracle P).run' ∅ := randomOracle_restrictQueries keys P covers ∅
  have packed := congrArg (Functor.map Prod.fst) (publicDigest_cache (publicBbsReader P) (fun _ => none))
  simp only [Functor.map_map] at packed
  have publicEq : (simulateQ randomOracle P).run' ∅ = Prod.fst <$> runPublic (publicBbsReader P) (fun _ => none) := by
    rw [← forward_public, StateT.run'_eq]
    exact packed.symm
  rw [← publicEq, ← restricted]
  let : MeasurableSpace A := ⊤
  apply EvalDistEq.symm
  apply EvalDistEq.of_evalDist_eq
  simpa only [observe,map_eq_bind_pure_comp,Function.comp_def] using
    evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable small

/-- Read both candidate seed digests in the original table after the virtual replay. -/
def checkTrial {A : Type} (P : OracleComp RawSHA A) (payload : A → ByteArray) (word : BindingDigest) :
    OracleComp RawSHA ((ByteArray × ByteArray) × BindingDigest × BindingDigest) := do
  let pair ← bbsTrialPayloads P payload word
  let left ← RawSHA.query (b0Key pair.1 bbsTag)
  let right ← RawSHA.query (b0Key pair.2 bbsTag)
  pure (pair,left,right)

private theorem checked_public {A : Type} (P : OracleComp RawSHA A) (payload : A → ByteArray)
    (word : BindingDigest) : publicBbsReader (checkTrial P payload word) =
        compareBbsSeeds (publicBbsReader (bbsTrialPayloads P payload word)) := by
  simp only [publicBbsReader,checkTrial,compareBbsSeeds,simulateQ_bind,simulateQ_spec_query,simulateQ_pure]

/-- At the original registered sample, charge a BBS replay collision using its actual number of
SHA calls even if the public table was presampled on a much larger footprint. -/
theorem sampledBbsTrial_collision_le {A : Type} {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (P : OracleComp RawSHA A) (payload : A → ByteArray) (word : BindingDigest) (q : Nat)
    (budget : IsQueryBoundP P (fun _ => True) q)
    (keys : Finset ByteArray) (covers : AllQueriesSatisfy (checkTrial P payload word) (· ∈ keys)) :
    Pr{let z ← $ᵗ (BbsWorldDraw limbs reps keys)}[
      let result := run (checkTrial P payload word) (bbsPublicFunction z)
      result.1.1 ≠ result.1.2 ∧ result.2.1 = result.2.2] ≤
      (((2*q+3) * ((2*q+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹) := by
  have law := (bbsPublicExecution fits (checkTrial P payload word) keys covers).prEvent_eq
    (fun z => z.1.1 ≠ z.1.2 ∧ z.2.1 = z.2.2)
  simp only [prEvent_map, checked_public] at law
  exact law.trans_le (bbsTrial_collision_le P payload word q budget)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
