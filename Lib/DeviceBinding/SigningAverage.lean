-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.FirstAccepting

/-! # Averaging first-accepting extraction over an independently drawn signing table

Each outer draw fixes the signing environment for the verifier and every extractor
rerun. The winning predicate may inspect that environment and the log of the original
prover pass. The probability loss and expected count use the same uniform bounds
as for a single environment.
-/

namespace DeviceBinding.Signing

open OracleComp OracleSpec ENNReal MeasureTheory Star Socket Rewinding

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

section Log

variable {Log : Type} (S : StarSetting m Stmt Proof Commit H Chal Out)

/-- Carry the per-pass log alongside the original prover output. The verifier uses
only the original output while the winning predicate can inspect both. -/
def loggedSetting : StarSetting m Stmt Proof Commit H Chal (Out × Log) where
  fs := S.fs
  stmt i z := S.stmt i z.1
  proof i z := S.proof i z.1
  hashIn := S.hashIn
  hashIn_inj := S.hashIn_inj
  ok z := S.ok z.1

@[simp] theorem loggedSetting_hashOf (i : Fin m) (z : Out × Log) :
    (loggedSetting S).hashOf i z = S.hashOf i z.1 := rfl

@[simp] theorem loggedSetting_ok (z : Out × Log) :
    (loggedSetting S).ok z = S.ok z.1 := rfl

@[simp] theorem loggedSetting_accepts [DecidableEq Chal] (z : Out × Log) (a : Fin m → Chal) :
    (loggedSetting S).accepts z a = S.accepts z.1 a := rfl

theorem loggedSetting_hashMult {d : ℕ} (hd : HashMult S d) : HashMult (loggedSetting (Log := Log) S) d := by
  intro h
  refine (Set.ncard_le_ncard ?_).trans (hd h)
  rintro i ⟨z, hz⟩
  exact ⟨z.1, hz⟩

@[simp] theorem loggedSetting_compatPairs [DecidableEq Chal] (κ : Fin m → PairSlot Chal)
    (z : Out × Log) (π₂ : (i : Fin m) → Proof i) :
    CompatPairs (loggedSetting S) κ z π₂ ↔ CompatPairs S κ z.1 π₂ := Iff.rfl

/-- Projecting the log out of a complete run preserves the prover output, verifier
queries and answers, and the final state of the shared challenge oracle. -/
theorem liveRun_loggedSetting [DecidableEq H]
    (P : OracleComp (ProverSpec H Chal) (Out × Log)) :
    (fun z => ((z.1.1.1, z.1.2), z.2)) <$> liveRun (loggedSetting S) P =
      liveRun S (Prod.fst <$> P) := by
  have h : (fun z : (Out × Log) × (Fin m → Chal) => (z.1.1, z.2)) <$>
        proveVerify (loggedSetting S) P = proveVerify S (Prod.fst <$> P) := by
    simp only [proveVerify, liftProver, simulateQ_map, bind_map_left, map_bind, map_pure,
      loggedSetting_hashOf]
  rw [liveRun, liveRun, ← h, simulateQ_map, StateT.run_map]

/-- Ignoring the log gives exactly the ordinary verifier run on the projected prover. -/
theorem starVerifyRun_loggedSetting [DecidableEq H] [DecidableEq Chal]
    (P : OracleComp (ProverSpec H Chal) (Out × Log)) :
    starVerifyRun (loggedSetting S) P = starVerifyRun S (Prod.fst <$> P) := by
  rw [starVerifyRun, starVerifyRun, ← liveRun_loggedSetting S P, Functor.map_map]
  rfl

end Log

section Average

variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Θ : Type} (S : StarSetting m Stmt Proof Commit H Chal Out)
variable (κ : Fin m → PairSlot Chal) (q : ℕ) (ensemble : ProbComp Θ)
variable (prover : Θ → OracleComp (ProverSpec H Chal) Out) (W : Θ → Out → Prop)

/-- The actual wrapped verifier run with its uniform queries interpreted in `ProbComp`. -/
noncomputable def starVerifyProb (P : OracleComp (ProverSpec H Chal) Out) : ProbComp Bool :=
  simulateQ (QueryImpl.ofLift unifSpec ProbComp + uniformSampleImpl (spec := (Unit →ₒ Chal)))
    (starVerifyRun S P)

/-- The interpretation preserves the verifier's original law. -/
theorem starVerifyProb_evalDistEq (P : OracleComp (ProverSpec H Chal) Out) :
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) := UniformAnswerMeasure.ofFiniteNonempty _
    starVerifyProb S P =ᵈ starVerifyRun S P := by
  let : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) := UniformAnswerMeasure.ofFiniteNonempty _
  exact FiatShamir.Fork.simulateQ_uniformImpl_evalDistEq _

/-- Verify a prover after drawing its signing environment. -/
noncomputable def averageStarVerify : ProbComp Bool :=
  ensemble >>= fun θ => starVerifyProb (restrictS S (W θ)) (prover θ)

/-- The probability in the mixed verifier experiment averages actual verifier probabilities. -/
theorem averageStarVerify_prEvent (p : Bool → Prop) :
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) := UniformAnswerMeasure.ofFiniteNonempty _
    letI : MeasurableSpace Θ := ⊤
    Pr{let b ← averageStarVerify S ensemble prover W}[p b] =
      ∫⁻ θ, Pr{let b ← starVerifyRun (restrictS S (W θ)) (prover θ)}[p b] ∂𝒟[ensemble] := by
  let : MeasurableSpace Θ := ⊤
  let : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) := UniformAnswerMeasure.ofFiniteNonempty _
  rw [averageStarVerify, prEvent_bind_eq_lintegral_of_discrete]
  exact lintegral_congr fun θ => (starVerifyProb_evalDistEq _ _).prEvent_eq p

/-- Draw the environment once, keep it with the original output and compatible
proofs, and report the count of complete prover runs unchanged. -/
noncomputable def averageFirstAccepting :
    ProbComp ((Θ × Option (Out × ((i : Fin m) → Proof i))) × ℕ) :=
  ensemble >>= fun θ => (fun z => ((θ, z.1), z.2)) <$> FirstAccepting.extract S κ q (prover θ)

/-- The uniform fixed-environment loss and complete-run bound hold with the same
constants for any ensemble of signing environments. -/
theorem firstAccepting_average (d ℓ : ℕ) (hd : HashMult S d)
    (hκ : ∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ)
    (hP : ∀ θ ∈ support ensemble, IsQueryBoundP (prover θ) (· matches .inr _) q) :
    let experiment := averageFirstAccepting S κ q ensemble prover
    (Pr{let b ← averageStarVerify S ensemble prover W}[b = true] -
      (d * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let z ← experiment}[∃ o π₂, z.1.2 = some (o, π₂) ∧
        S.ok o = true ∧ W z.1.1 o ∧ CompatPairs S κ o π₂]) ∧
    expRuns experiment ≤ 1 + (d * (q + m) : ℝ≥0∞) := by
  let : MeasurableSpace Θ := ⊤
  let : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) := UniformAnswerMeasure.ofFiniteNonempty _
  let loss : ℝ≥0∞ := (d * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal
  let ε θ := Pr{let b ← starVerifyRun (restrictS S (W θ)) (prover θ)}[b = true]
  let win θ (z : Option (Out × ((i : Fin m) → Proof i))) :=
    ∃ o π₂, z = some (o, π₂) ∧ S.ok o = true ∧ W θ o ∧ CompatPairs S κ o π₂
  dsimp only
  constructor
  · change Pr{let b ← averageStarVerify S ensemble prover W}[b = true] - loss ≤
      Pr{let z ← averageFirstAccepting S κ q ensemble prover}[win z.1.1 z.1.2]
    rw [averageStarVerify_prEvent, averageFirstAccepting, prEvent_bind_eq_lintegral_of_discrete]
    refine (lintegral_sub_le ensemble ε loss).trans (lintegral_mono_ae ?_)
    refine ae_evalDist_of_forall_mem_support _ fun θ hθ => ?_
    have h := (FirstAccepting.firstAcceptingPair S κ d ℓ hd hκ q (prover θ) (hP θ hθ) (W θ)).1
    simpa only [prEvent_norm, win] using h
  · rw [averageFirstAccepting, expRuns_eq_expectedCalls, expectedCalls_bind]
    calc
      _ ≤ ∫⁻ _θ, (1 + (d * (q + m) : ℝ≥0∞)) ∂𝒟[ensemble] := by
        refine lintegral_mono fun θ => ?_
        rw [expectedCalls_map_output, ← expRuns_eq_expectedCalls]
        exact FirstAccepting.extract_cost S κ d hd q (prover θ)
      _ = _ := by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

end Average
end DeviceBinding.Signing
