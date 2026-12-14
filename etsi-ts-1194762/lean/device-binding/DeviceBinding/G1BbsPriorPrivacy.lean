-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1BbsMixedPrivacy
import DeviceBinding.G1ScalarContinuation

/-! # Registered BBS privacy with prior mixed-oracle queries -/

namespace DeviceBinding.AcceptedTranscript.G2.FourEntryHolderConfig

open BbsVectorPrivacy CanonicalFourSlot OracleComp OracleSpec ENNReal MeasureTheory Socket

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig}
variable (h : FourEntryHolderConfig L N U k Tom cfg)

private theorem bbsAttempt_preserves (cache : h.Cache)
    {out : Option (BbsStageOutput L N) × h.Cache} (supported : out ∈ support (h.bbsAttempt.run cache)) :
    ∀ key reply, cache key = some reply → out.2 key = some reply := by
  rw [← support_eq_of_evalDistEq (h.bbsAttempt_uniformTape cache)] at supported
  obtain ⟨tape, _, reached⟩ := (mem_support_bind_iff _ _ _).mp supported
  unfold bbsAttemptWithTape at reached
  split at reached
  · simp only [bbsAttemptFromCoins, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at reached
    obtain ⟨entry, lookup, rfl⟩ := reached
    exact (scalarStep_support _ _ lookup).2
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    rw [reached]
    exact fun _ _ present => present

private theorem bbsRetries_preserve (retries : Nat) (cache : h.Cache)
    {out : Option (BbsStageOutput L N) × h.Cache}
    (supported : out ∈ support ((firstOrRetry h.bbsAttempt retries).run cache)) :
    ∀ key reply, cache key = some reply → out.2 key = some reply := by
  induction retries generalizing cache with
  | zero => exact h.bbsAttempt_preserves cache supported
  | succ n ih =>
    change out ∈ support (h.bbsAttempt.run cache >>= _) at supported
    obtain ⟨⟨_ | a, next⟩, first, rest⟩ := (mem_support_bind_iff _ _ _).mp supported
    · exact fun key reply present => ih next rest key reply (h.bbsAttempt_preserves cache first key reply present)
    · rw [support_pure, Set.mem_singleton_iff] at rest
      rw [rest]
      exact h.bbsAttempt_preserves cache first

/-- All occupied addresses retain their raw replies after the real wide
stage, including pre-query failures and response aborts on any retry. -/
theorem bbsWideStage_preserves (cache : h.Cache)
    {out : Option (BbsStageOutput L N) × h.Cache} (supported : out ∈ support (h.bbsWideStage.run cache)) :
    ∀ key reply, cache key = some reply → out.2 key = some reply := by
  classical
  have reached := h.bbsWideStage_support_subset cache supported
  by_cases commit : ∀ j, h.bbsStatement.commitments j ≠ 0
  · have stage : h.bbsStage = firstOrRetry h.bbsAttempt h.bbsRetries := ite_eq_left commit
    rw [stage] at reached
    exact h.bbsRetries_preserve h.bbsRetries cache reached
  · have stage : h.bbsStage = pure none := ite_eq_right commit
    rw [stage, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    rw [reached]
    exact fun _ _ present => present

/-- A payload is a possible hit only if its encoded D point is the one
selected by the second raw randomizer. This overcounts pre-query aborts. -/
private def couldHit (tape : AttemptTape BLSScalar U N) (text : ByteArray) : Prop :=
  ∃ a : Announcements BlsG1 N,
    bbsPortPayload h.request (h.bbsPublic.fields a) (firstPort a) = text ∧
    tape.1.2 • signedPoint h.bbsStatement h.bbsWitness = a.D

private theorem couldHit_le (x : BLSScalar) (rel : Related h.bbsStatement x h.bbsWitness)
    (bound : L ≤ 128) (text : ByteArray) :
    Pr{let t ← $ᵗ AttemptTape BLSScalar U N}[h.couldHit t text] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  by_cases existsText : ∃ a : Announcements BlsG1 N,
      bbsPortPayload h.request (h.bbsPublic.fields a) (firstPort a) = text
  · obtain ⟨a, rfl⟩ := existsText
    let scale (v : BLSScalar) := v • signedPoint h.bbsStatement h.bbsWitness
    refine (prEvent_mono _ _ (fun t => scale t.1.2 = a.D) (fun t hit => ?_)).trans ?_
    · obtain ⟨b, same, point⟩ := hit
      exact point.trans (congrArg BbsPortStatement.D (bbsPortPayload_inj h.request bound same).1)
    · rw [SampleableType.prEvent_uniformSample_fst (β := Masks BLSScalar U N)
        (fun r : BLSScalar × BLSScalar => scale r.2 = a.D)]
      refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun _ => ?_
      have injective : Function.Injective scale := smul_left_injective BLSScalar rel.signed_nonzero
      simpa only [Nat.card_zmod] using SampleableType.prEvent_uniformSample_apply_eq_le injective a.D
  · refine (prEvent_eq_zero_of_forall_not _ _ ?_).trans_le zero_le
    rintro _ ⟨a, same, _⟩
    exact existsText ⟨a, same⟩

/-- Start with a single fresh attempt on an empty table. Older replies
fill only addresses untouched by the fresh attempt. This gives exactly
the simulator's overwrite behavior, including on post-query aborts. -/
private def withPrior (cache : h.Cache) (out : Option (BbsStageOutput L N) × h.Cache) :
    Option (BbsStageOutput L N) × h.Cache :=
  (out.1, fun key => (out.2 key).orElse fun _ => cache key)

private theorem withPrior_update (cache : h.Cache) (key : Key) (reply : FieldWord × h.DeviceReply) :
    (fun j => (Function.update (fun _ => none) key (some reply) j).orElse fun _ => cache j) =
      Function.update cache key (some reply) := by
  funext j
  by_cases same : j = key
  · subst j
    rw [Function.update_self, Function.update_self]
    rfl
  · rw [Function.update_of_ne same, Function.update_of_ne same]
    rfl

private theorem freshSim_withPrior (base : Nonzero BlsG1) (x : BLSScalar) (cache : h.Cache) :
    (h.withPrior cache <$> (h.bbsPublic.freshSim base x).run (fun _ => none)) =
      (h.bbsPublic.freshSim base x).run cache := by
  simp only [BbsPublic.freshSim, StateT.run, map_bind, Functor.map_map]
  apply bind_congr
  intro reply
  congr 1
  funext attempt
  rcases attempt with ⟨_ | a, masks⟩
  · rfl
  · exact Prod.ext rfl (h.withPrior_update cache (h.bbsPublic.key a) reply)

private theorem tape_withPrior (cache : h.Cache) (prior : Finset ByteArray)
    (cover : CoversScalarSlot 0 prior cache) (tape : AttemptTape BLSScalar U N)
    (miss : ¬ ∃ text ∈ prior, h.couldHit tape text) :
    (h.bbsAttemptWithTape tape).run cache =
      h.withPrior cache <$> (h.bbsAttemptWithTape tape).run (fun _ => none) := by
  classical
  by_cases ok : tape.1.1 ≠ 0 ∧ tape.1.2 ≠ 0
  · let r : Nonzero BLSScalar × Nonzero BLSScalar := (⟨tape.1.1, ok.1⟩, ⟨tape.1.2, ok.2⟩)
    let a := first h.bbsStatement h.bbsWitness r tape.2
    have fresh : cache (h.bbsPublic.key a) = none := by
      cases eq : cache (h.bbsPublic.key a) with
      | none => rfl
      | some reply =>
        have covered := cover (bbsPortPayload h.request (h.bbsPublic.fields a) (firstPort a))
          (show (cache (h.bbsPublic.key a)).isSome from by simp [eq])
        exact (miss ⟨_, covered, a, rfl, rfl⟩).elim
    have keyEq : bbsAttemptKey h.request h.bbsStatement h.bbsWitness h.bbsBuilder (r, tape.2) =
        h.bbsPublic.key a := rfl
    simp only [bbsAttemptWithTape, dite_eq_left ok, bbsAttemptFromCoins, StateT.run_bind, StateT.run_pure]
    rw [keyEq, roStep_run_fresh _ _ fresh, roStep_run_fresh _ _ rfl, bind_map_left, bind_map_left, map_bind]
    apply bind_congr
    intro reply
    rw [map_pure]
    exact congrArg pure (Prod.ext rfl (h.withPrior_update cache (h.bbsPublic.key a) reply).symm)
  · simp only [bbsAttemptWithTape, dite_eq_right ok, StateT.run_pure, map_pure]
    rfl

/-- Only tapes capable of reaching one of the previously queried slot-zero
payloads need be charged. All other tapes agree on both output and cache. -/
private theorem bbsAttempt_prior_tv (x : BLSScalar) (rel : Related h.bbsStatement x h.bbsWitness)
    (bound : L ≤ 128) (cache : h.Cache) (prior : Finset ByteArray) (cover : CoversScalarSlot 0 prior cache) :
    let : MeasurableSpace (Option (BbsStageOutput L N) × h.Cache) := ⊤
    measureETVDist (h.bbsAttempt.run cache) (h.withPrior cache <$> h.bbsAttempt.run (fun _ => none)) ≤
      (prior.card : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹ := by
  dsimp only
  let : MeasurableSpace (Option (BbsStageOutput L N) × h.Cache) := ⊤
  let : MeasurableSpace (AttemptTape BLSScalar U N) := ⊤
  let draw := ($ᵗ AttemptTape BLSScalar U N : ProbComp _)
  let bad : Set (AttemptTape BLSScalar U N) := {t | ∃ text ∈ prior, h.couldHit t text}
  rw [← Socket.measureETVDist_congr (h.bbsAttempt_uniformTape cache)
    ((h.bbsAttempt_uniformTape (fun _ => none)).map (h.withPrior cache)), map_bind]
  have split := measureETVDist_bind_bind_le_of_bad draw
    (fun t => (h.bbsAttemptWithTape t).run cache)
    (fun t => h.withPrior cache <$> (h.bbsAttemptWithTape t).run (fun _ => none))
    Measurable.of_discrete Measurable.of_discrete (bad := bad) MeasurableSet.of_discrete 0 ?_
  · have mass : 𝒟[draw] bad = Pr{let t ← draw}[∃ text ∈ prior, h.couldHit t text] :=
      (prEvent_eq_evalDist_of_discrete draw (fun t => ∃ text ∈ prior, h.couldHit t text)).symm
    rw [mass, zero_mul, add_zero] at split
    refine split.trans ?_
    calc
      _ ≤ ∑ text ∈ prior, Pr{let t ← draw}[h.couldHit t text] := prEvent_exists_finset_le _ _ _
      _ ≤ ∑ _text ∈ prior, (blsOrder : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum (fun text _ => h.couldHit_le x rel bound text)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · filter_upwards with tape miss
    rw [h.tape_withPrior cache prior cover tape miss, measureETVDist_self]

/-- First-attempt sampler and retry costs plus one uniform-field point
probability for each prior BBS payload. -/
noncomputable def bbsPriorSimulationLoss (U N q : Nat) : ℝ≥0∞ :=
  bbsFreshSimulationLoss U N + (q : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹

/-- Run the unchanged public simulator from a mixed cache covered at slot
zero. A first-attempt abort pays for any remaining real retries. The cache
on a first-attempt success is included in the comparison. -/
theorem bbsWideStage_prior_stageSim_tv (base : Nonzero BlsG1) (x : BLSScalar)
    (rel : (∀ j, h.bbsStatement.commitments j ≠ 0) → Related h.bbsStatement x h.bbsWitness)
    (bound : L ≤ 128) (cache : h.Cache) (prior : Finset ByteArray) (cover : CoversScalarSlot 0 prior cache) :
    let : MeasurableSpace (Option (BbsStageOutput L N) × h.Cache) := ⊤
    measureETVDist (h.bbsWideStage.run cache) ((h.bbsPublic.stageSim base x).run cache) ≤
      bbsPriorSimulationLoss U N prior.card := by
  classical
  dsimp only
  let : MeasurableSpace (Option (BbsStageOutput L N) × h.Cache) := ⊤
  by_cases commit : ∀ j, h.bbsStatement.commitments j ≠ 0
  · have wide : h.bbsWideStage = firstOrRetry h.bbsWideAttempt h.bbsRetries := ite_eq_left commit
    have sim : h.bbsPublic.stageSim (Device := h.DeviceReply) base x = h.bbsPublic.freshSim base x :=
      ite_eq_left commit
    let independent : ScalarRun h.DeviceReply (Option (BbsStageOutput L N)) :=
      fun c => h.withPrior c <$> h.bbsAttempt.run (fun _ => none)
    have law : independent.run cache =ᵈ (h.bbsPublic.freshSim base x).run cache := by
      rw [← h.freshSim_withPrior base x cache]
      exact (h.bbsAttempt_fresh_sim base x (rel commit) (fun _ => none) (fun _ => rfl)).map _
    rw [wide, sim, ← Socket.measureETVDist_congr EvalDistEq.rfl law]
    have first := (measureETVDist_triangle (h.bbsWideAttempt.run cache) (h.bbsAttempt.run cache)
      (independent.run cache)).trans (add_le_add (h.bbsWideAttempt_tv cache)
        (h.bbsAttempt_prior_tv x (rel commit) bound cache prior cover))
    have abort : Pr{let z ← independent.run cache}[z.1 = none] ≤ bbsFirstAttemptLoss U N := by
      unfold independent
      rw [StateT.run, prEvent_map]
      exact h.bbsAttempt_empty_abort_le x (rel commit) commit
    refine (firstOrRetry_first_tv h.bbsWideAttempt independent h.bbsRetries cache _ first).trans ?_
    exact (add_le_add le_rfl abort).trans_eq (by unfold bbsPriorSimulationLoss bbsFreshSimulationLoss; ac_rfl)
  · have wide : h.bbsWideStage = pure none := ite_eq_right commit
    have sim : h.bbsPublic.stageSim (Device := h.DeviceReply) base x = pure none := ite_eq_right commit
    rw [wide, sim, measureETVDist_self]
    exact zero_le

end DeviceBinding.AcceptedTranscript.G2.FourEntryHolderConfig
