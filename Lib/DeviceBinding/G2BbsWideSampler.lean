-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.ScalarSampling
import DeviceBinding.G2FourHolder

/-! # The registered BBS stage with independent 48-octet draws

This version uses the same witness, announcements, challenge key and response
checks as the uniform-field holder. Each attempted raw randomizer and mask
comes from its own 48-octet word. The first-attempt comparison includes its
whole output and reached mixed cache. -/

namespace DeviceBinding.AcceptedTranscript.G2

open BbsVectorPrivacy CanonicalFourSlot OracleComp OracleSpec ENNReal MeasureTheory Socket

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig}

private abbrev AttemptIndex (U N : Nat) := Fin 5 ⊕ Fin U ⊕ Fin N

private def attemptTapeEquiv : AttemptTape BLSScalar U N ≃ (AttemptIndex U N → BLSScalar) where
  toFun t
    | .inl 0 => t.1.1
    | .inl 1 => t.1.2
    | .inl 2 => t.2.1
    | .inl 3 => t.2.2.1
    | .inl 4 => t.2.2.2.1
    | .inr (.inl j) => t.2.2.2.2.1 j
    | .inr (.inr j) => t.2.2.2.2.2 j
  invFun v := ((v (.inl 0), v (.inl 1)), v (.inl 2), v (.inl 3), v (.inl 4),
    fun j => v (.inr (.inl j)), fun j => v (.inr (.inr j)))
  left_inv t := by rfl
  right_inv v := by
    funext j
    rcases j with i | i | i
    · fin_cases i <;> rfl
    · rfl
    · rfl

private def vectorFnEquiv (A : Type) (n : ℕ) : List.Vector A n ≃ (Fin n → A) where
  toFun := List.Vector.get
  invFun := List.Vector.ofFn
  left_inv := List.Vector.ofFn_get
  right_inv := fun f => funext (List.Vector.get_ofFn f)

-- The vector form and its list form denote the same independent draws.
private theorem uniformVector_toList {A : Type} [SampleableType A] (n : Nat) :
    (List.Vector.toList <$> ($ᵗ List.Vector A n)) =ᵈ OracleComp.replicate n ($ᵗ A) := by
  induction n with
  | zero =>
    simp only [OracleComp.replicate_zero]
    have h : (fun _ : List.Vector A 0 => ([] : List A)) = List.Vector.toList := by
      funext v
      exact (List.eq_nil_of_length_eq_zero (List.Vector.toList_length v)).symm
    rw [← h, map_eq_bind_pure_comp]
    exact EvalDistEq.bind_const _ _
  | succ n ih =>
    refine (EvalDistEq.map (SampleableType.evalDistEq_uniformSample_vector_succ (α := A) n)
      List.Vector.toList).trans ?_
    rw [OracleComp.replicate_succ_bind]
    simp only [map_bind, map_pure, List.Vector.toList_cons]
    refine EvalDistEq.bind_right ($ᵗ A : ProbComp A) fun a => ?_
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      using EvalDistEq.map ih (List.cons a)

/-- The reserved core scalars for one BBS attempt, excluding the already
prepared commitment openings. -/
def attemptScalarBudget (U N : Nat) : Nat := U + N + 5

private theorem attemptIndex_card : Fintype.card (AttemptIndex U N) = attemptScalarBudget U N := by
  simp only [Fintype.card_sum, Fintype.card_fin, attemptScalarBudget]
  omega

private noncomputable def attemptIndexFin : AttemptIndex U N ≃ Fin (attemptScalarBudget U N) :=
  Fintype.equivFinOfCardEq attemptIndex_card

/-- Read the two randomizers and the complete hidden and committed response
mask vectors from a single attempt's ordered scalar words. -/
noncomputable def decodeAttemptTape {r : Nat} [NeZero r] (codec : Fin r ≃ BLSScalar)
    (xs : List (Fin r)) : AttemptTape BLSScalar U N :=
  attemptTapeEquiv.symm (fun i => codec (xs.getD (attemptIndexFin i).val 0))

/-- The fixed indexing of independent uniform residues reproduces the exact
joint law of the uniform raw randomizers and full-vector masks. -/
theorem decodeAttemptTape_uniform {r : Nat} [NeZero r] (codec : Fin r ≃ BLSScalar) :
    ((decodeAttemptTape (U := U) (N := N) codec) <$>
      OracleComp.replicate (attemptScalarBudget U N) ($ᵗ Fin r)) =ᵈ ($ᵗ AttemptTape BLSScalar U N) := by
  let reindex := (Equiv.piCongrLeft (fun _ => Fin r) (attemptIndexFin (U := U) (N := N))).symm
  let decorate : (AttemptIndex U N → Fin r) ≃ (AttemptIndex U N → BLSScalar) := Equiv.piCongrRight (fun _ => codec)
  let packed := (vectorFnEquiv _ _).trans (reindex.trans (decorate.trans attemptTapeEquiv.symm))
  refine (EvalDistEq.map (uniformVector_toList (A := Fin r) (attemptScalarBudget U N)).symm _).trans ?_
  rw [← comp_map]
  have he : decodeAttemptTape (U := U) (N := N) codec ∘ List.Vector.toList = packed := by
    funext v
    change attemptTapeEquiv.symm (fun i => codec (v.toList.getD (attemptIndexFin i).val 0)) =
      attemptTapeEquiv.symm (fun i => codec (v.get (attemptIndexFin i)))
    apply congrArg attemptTapeEquiv.symm
    funext i
    have hi : (attemptIndexFin i).val < v.toList.length := by simp
    rw [List.Vector.get_eq_get_toList, ← List.getElem_eq_getD (h := hi) 0]
    rfl
  rw [he]
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective packed.bijective

/-- One sampler replacement term for each of the two randomizers, three base
masks, hidden message masks and committed opening masks. -/
noncomputable def bbsAttemptSamplerLoss (U N : Nat) : ℝ≥0∞ :=
  (attemptScalarBudget U N : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹

namespace FourEntryHolderConfig

variable (h : FourEntryHolderConfig L N U k Tom cfg)

/-- Consume one reserved raw tape and run the actual registered attempt.
An unusable raw randomizer leaves the cache without a query. -/
noncomputable def bbsAttemptWithTape (tape : AttemptTape BLSScalar U N) :
    ScalarRun h.DeviceReply (Option (BbsStageOutput L N)) :=
  if ok : tape.1.1 ≠ 0 ∧ tape.1.2 ≠ 0 then
    bbsAttemptFromCoins h.request h.bbsStatement h.bbsWitness h.bbsBuilder
      ((⟨tape.1.1, ok.1⟩, ⟨tape.1.2, ok.2⟩), tape.2)
  else pure none

/-- The actual uniform-field attempt can draw its complete tape before the first check. -/
theorem bbsAttempt_uniformTape (cache : h.Cache) :
    (($ᵗ AttemptTape BLSScalar U N) >>= fun tape => (h.bbsAttemptWithTape tape).run cache) =ᵈ
      h.bbsAttempt.run cache := by
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bbsAttempt, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  refine EvalDistEq.rfl.bind fun r => ?_
  by_cases ok : r.1 ≠ 0 ∧ r.2 ≠ 0
  · simp only [bbsAttemptWithTape, dite_eq_left ok, bbsFromSampler, bbsCoinsFromRandomizers,
      StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    exact EvalDistEq.rfl
  · simp only [bbsAttemptWithTape, dite_eq_right ok]
    exact EvalDistEq.bind_const _ _

/-- Sample all scalar coordinates from independent uniform 48-octet words.
Unused masks are pre-sampled even if the raw randomizer check aborts. -/
noncomputable def bbsWideAttempt : ScalarRun h.DeviceReply (Option (BbsStageOutput L N)) := fun cache => do
  let words ← OracleComp.replicate (attemptScalarBudget U N)
    (Socket.wordResidue (r := blsOrder) <$> ($ᵗ FieldWord))
  (h.bbsAttemptWithTape (decodeAttemptTape (ZMod.finEquiv blsOrder).toEquiv words)).run cache

/-- The uniform-field attempt can draw every decoded wide tape. The
registered continuation runs from the same cache and retains the same output. -/
theorem bbsWideAttempt_support_subset (cache : h.Cache) :
    support (h.bbsWideAttempt.run cache) ⊆ support (h.bbsAttempt.run cache) := by
  rw [← support_eq_of_evalDistEq (h.bbsAttempt_uniformTape cache)]
  intro out hout
  change out ∈ support (OracleComp.replicate (attemptScalarBudget U N)
    (Socket.wordResidue (r := blsOrder) <$> ($ᵗ FieldWord)) >>= _) at hout
  obtain ⟨words, _, wordRun⟩ := (mem_support_bind_iff _ _ _).mp hout
  exact (mem_support_bind_iff _ _ _).mpr
    ⟨decodeAttemptTape (ZMod.finEquiv blsOrder).toEquiv words, mem_support_uniformSample _, wordRun⟩

private theorem firstOrRetry_support_mono {A Device : Type} (wide uniform : ScalarRun Device (Option A))
    (hAttempt : ∀ cache, support (wide.run cache) ⊆ support (uniform.run cache)) (n : Nat)
    (cache : Socket.Cache Key (FieldWord × Device)) :
    support ((firstOrRetry wide n).run cache) ⊆ support ((firstOrRetry uniform n).run cache) := by
  induction n generalizing cache with
  | zero => exact hAttempt cache
  | succ n ih =>
    intro out hout
    change out ∈ support (wide.run cache >>= _) at hout
    change out ∈ support (uniform.run cache >>= _)
    obtain ⟨⟨_ | a, next⟩, hFirst, hRest⟩ := (mem_support_bind_iff _ _ _).mp hout
    · exact (mem_support_bind_iff _ _ _).mpr ⟨(none, next), hAttempt cache hFirst, ih next hRest⟩
    · exact (mem_support_bind_iff _ _ _).mpr ⟨(some a, next), hAttempt cache hFirst, hRest⟩

set_option maxHeartbeats 600000 in
/-- Replacing the complete scalar tape costs at most one sampler term per
coordinate, for every incoming cache. -/
theorem bbsWideAttempt_tv (cache : h.Cache) :
    let : MeasurableSpace (Option (BbsStageOutput L N) × h.Cache) := ⊤
    measureETVDist (h.bbsWideAttempt.run cache) (h.bbsAttempt.run cache) ≤ bbsAttemptSamplerLoss U N := by
  let : MeasurableSpace (Option (BbsStageOutput L N) × h.Cache) := ⊤
  change measureETVDist (h.bbsWideAttempt.run cache) (h.bbsAttempt.run cache) ≤ bbsAttemptSamplerLoss U N
  let codec := (ZMod.finEquiv blsOrder).toEquiv
  let run (tape : AttemptTape BLSScalar U N) := (h.bbsAttemptWithTape tape).run cache
  have law := (decodeAttemptTape_uniform (U := U) (N := N) codec).bind_left run
  rw [bind_map_left] at law
  have uniformLaw := law.trans (h.bbsAttempt_uniformTape cache)
  rw [← Socket.measureETVDist_congr EvalDistEq.rfl uniformLaw]
  exact Socket.wordResidue_48octetTape_tv blsOrder (by decide) (attemptScalarBudget U N)
    (fun words => run (decodeAttemptTape codec words))

set_option maxHeartbeats 600000 in
/-- A fresh first attempt pays its uniform-field abort bound plus the actual
48-octet tape replacement term. -/
theorem bbsWideAttempt_empty_abort_le (x : BLSScalar) (rel : Related h.bbsStatement x h.bbsWitness)
    (commit : ∀ j, h.bbsStatement.commitments j ≠ 0) :
    Pr{let z ← h.bbsWideAttempt.run (fun _ => none)}[z.1 = none] ≤
      bbsFirstAttemptLoss U N + bbsAttemptSamplerLoss U N := by
  let : MeasurableSpace (Option (BbsStageOutput L N) × h.Cache) := ⊤
  have hex := prEvent_le_prEvent_add_measureETVDist (h.bbsWideAttempt.run (fun _ => none))
    (h.bbsAttempt.run (fun _ => none)) (fun z => z.1 = none) Measurable.of_discrete
  exact hex.trans (add_le_add (h.bbsAttempt_empty_abort_le x rel commit) (h.bbsWideAttempt_tv _))

/-- Keep the early commitment check and the original retry rule. Each reached
attempt samples its own independent wide scalar tape. -/
noncomputable def bbsWideStage : ScalarRun h.DeviceReply (Option (BbsStageOutput L N)) := by
  classical
  exact if ∀ j, h.bbsStatement.commitments j ≠ 0 then firstOrRetry h.bbsWideAttempt h.bbsRetries else pure none

/-- Inclusion of the attempt supports lifts to the same early commitment
check and every cap, keeping the complete reached cache on each retry. -/
theorem bbsWideStage_support_subset (cache : h.Cache) :
    support (h.bbsWideStage.run cache) ⊆ support (h.bbsStage.run cache) := by
  classical
  by_cases commit : ∀ j, h.bbsStatement.commitments j ≠ 0
  · have wide : h.bbsWideStage = firstOrRetry h.bbsWideAttempt h.bbsRetries := ite_eq_left commit
    have uniform : h.bbsStage = firstOrRetry h.bbsAttempt h.bbsRetries := ite_eq_left commit
    rw [wide, uniform]
    exact firstOrRetry_support_mono h.bbsWideAttempt h.bbsAttempt h.bbsWideAttempt_support_subset h.bbsRetries cache
  · have wide : h.bbsWideStage = pure none := ite_eq_right commit
    have uniform : h.bbsStage = pure none := ite_eq_right commit
    rw [wide, uniform]

/-- At every retry cap the final abort implies the first attempt failed.
Only the first attempt's sampler replacement term is needed in this bound. -/
theorem bbsWideStage_empty_abort_le (x : BLSScalar) (rel : Related h.bbsStatement x h.bbsWitness)
    (commit : ∀ j, h.bbsStatement.commitments j ≠ 0) :
    Pr{let z ← h.bbsWideStage.run (fun _ => none)}[z.1 = none] ≤
      bbsFirstAttemptLoss U N + bbsAttemptSamplerLoss U N := by
  classical
  have stage : h.bbsWideStage = firstOrRetry h.bbsWideAttempt h.bbsRetries := ite_eq_left commit
  rw [stage]
  exact (firstOrRetry_abort_le h.bbsWideAttempt h.bbsRetries _).trans (h.bbsWideAttempt_empty_abort_le x rel commit)

end FourEntryHolderConfig

variable [AddCommGroup Tom] [Module TomScalar Tom]

/-- The same four stages on the same cache, using wide words for BBS randomness. -/
noncomputable def fourEntryHolderWideBbs (h : FourEntryHolderConfig L N U k Tom cfg) :
    ScalarRun h.DeviceReply (Option h.Output) :=
  fourStages h.bbsWideStage (fun _ => h.dateStage) (fun _ _ => h.pseudonymStage) (fun _ _ _ => h.deviceStage)

/-- Every wide-word holder execution is supported by the uniform-field
holder on the same initial cache, with the same typed result and final cache. -/
theorem fourEntryHolderWideBbs_support_subset (h : FourEntryHolderConfig L N U k Tom cfg) (cache : h.Cache) :
    support ((fourEntryHolderWideBbs h).run cache) ⊆ support ((fourEntryHolder h).run cache) := by
  intro out hout
  change out ∈ support (h.bbsWideStage.run cache >>= _) at hout
  change out ∈ support (h.bbsStage.run cache >>= _)
  obtain ⟨z, hz, tailRun⟩ := (mem_support_bind_iff _ _ _).mp hout
  exact (mem_support_bind_iff _ _ _).mpr ⟨z, h.bbsWideStage_support_subset cache hz, tailRun⟩

/-- Under the same admitted openings and conditional signer policy, replacing
BBS randomness with wide words adds the single first-attempt tape budget. -/
theorem fourEntryHolderWideBbs_abort_le (h : FourEntryHolderConfig L N U k Tom cfg)
    (issuerExponent : BLSScalar) (admitted : h.Admitted issuerExponent) (signerTail : ℝ≥0∞)
    (hDigest : ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
      let T := SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho
      let α := zeroRepresentativeMass (h.deviceContext.message T) h.deviceContext.digest
      (α + SignatureRetry.chordBudget * (1 - α)) ^ h.deviceContext.cap ≤ signerTail) :
    Pr{let z ← (fourEntryHolderWideBbs h).run (fun _ => none)}[z.1 = none] ≤
      h.abortLoss signerTail + bbsAttemptSamplerLoss U N := by
  have hb := fourStages_abort_le h.bbsWideStage (fun _ => h.dateStage) (fun _ _ => h.pseudonymStage)
    (fun _ _ _ => h.deviceStage) (fun _ => none) _ pseudonymWideMaskLoss _
    (h.bbsWideStage_empty_abort_le issuerExponent admitted.related admitted.nonzeroCommitments)
    (fun _ _ _ _ cache _ => registeredPseudonymWideMask_abort_le h.pseudonymCfg h.request.pedersen
      h.pseudonymStatement h.pseudonymOpenings admitted.pseudonym cache)
    (fun _ _ _ _ _ _ _ cache _ => h.deviceStage_abort_le cache admitted.device.limbed signerTail (fun rho =>
      (SharedBitLocalPrivacy.cappedRetryFailure_le h.deviceContext h.deviceWitness admitted.device.secretNonzero
        (SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho)).trans (hDigest rho)))
  simpa only [fourEntryHolderWideBbs, FourEntryHolderConfig.abortLoss, add_assoc, add_comm, add_left_comm] using hb

end DeviceBinding.AcceptedTranscript.G2
