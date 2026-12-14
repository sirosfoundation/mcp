-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2SeparatePADevice
import DeviceBinding.G1RegisteredDateTape

/-! # The registered four stages with separate PA words on one mixed table -/

open OracleComp OracleSpec Socket ENNReal

namespace DeviceBinding.AcceptedTranscript.G2.SeparatePA

open CanonicalFourSlot BbsVectorPrivacy FourEntryHolderConfig

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

variable {cfg : TransferConfig} {L N U k : Nat} (h : FourEntryHolderConfig L N U k TomPoint cfg)

abbrev FullReply := DeviceAnswer .separatePA h.deviceContext.stmt.commitments.length cfg.reps cfg.bc
abbrev Table := FullTable h.deviceContext
abbrev DateProof := Agm.Range.Proof BLSScalar BlsG1
abbrev PmProof (k : Nat) := Pseudonym.Proof BLSScalar k
abbrev PrivateOutput := BbsStageOutput L N × DateProof × PmProof k × h.DeviceView × List Held

def forget (a : PrivateOutput h) : h.Output := (a.1,a.2.1,a.2.2.1,a.2.2.2.1)

private noncomputable def attemptWithTape (tape : AttemptTape BLSScalar U N) :
    ScalarRun (FullReply h) (Option (BbsStageOutput L N)) :=
  if ok : tape.1.1 ≠ 0 ∧ tape.1.2 ≠ 0 then
    bbsAttemptFromCoins h.request h.bbsStatement h.bbsWitness h.bbsBuilder
      ((⟨tape.1.1, ok.1⟩, ⟨tape.1.2, ok.2⟩), tape.2)
  else pure none

private noncomputable def attempt : ScalarRun (FullReply h) (Option (BbsStageOutput L N)) := fun cache => do
  let words ← OracleComp.replicate (attemptScalarBudget U N)
    (Socket.wordResidue (r := blsOrder) <$> ($ᵗ FieldWord))
  (attemptWithTape h (decodeAttemptTape (ZMod.finEquiv blsOrder).toEquiv words)).run cache

noncomputable def bbs : ScalarRun (FullReply h) (Option (BbsStageOutput L N)) := by
  classical
  exact if ∀ j, h.bbsStatement.commitments j ≠ 0 then firstOrRetry (attempt h) h.bbsRetries else pure none

noncomputable def date : ScalarRun (FullReply h) DateProof :=
  dateFromTape h.dateCfg h.request.pedersen h.dateStatement h.dateCyclic h.dateOpening h.dateTape

noncomputable def nym : ScalarRun (FullReply h) (Option (PmProof k)) :=
  pseudonymFromSampler h.pseudonymCfg h.request.pedersen h.pseudonymStatement h.pseudonymOpenings
    (registeredPseudonymWideMask k)

/-- The retained responders are private even on success. On abort the cache
survives and the entire preparation is discarded. -/
noncomputable def lastStage : ScalarRun (FullReply h) (Option (h.DeviceView × List Held)) := by
  classical
  exact fun cache => (fun o =>
    (if SharedBitFSPrivacy.aborts o.1.view then none else some (o.1.view,o.2), o.1.cache)) <$>
      device h.deviceContext h.deviceWitness h.deviceCodec cache

/-- Fixed DATE tape, with all four real stages in registered query order. -/
noncomputable def holder : ScalarRun (FullReply h) (Option (PrivateOutput h)) :=
  fourStages (bbs h) (fun _ => date h) (fun _ _ => nym h) (fun _ _ _ => lastStage h)

private theorem attempt_project (cache : Table h) :
    Prod.map id projectCache <$> (attempt h).run cache =ᵈ h.bbsWideAttempt.run (projectCache cache) := by
  simp only [attempt, bbsWideAttempt, StateT.run, map_bind]
  refine EvalDistEq.rfl.bind fun words => ?_
  let tape := decodeAttemptTape (U := U) (N := N) (ZMod.finEquiv blsOrder).toEquiv words
  change Prod.map id projectCache <$> (attemptWithTape h tape).run cache =ᵈ
    (h.bbsAttemptWithTape tape).run (projectCache cache)
  by_cases ok : tape.1.1 ≠ 0 ∧ tape.1.2 ≠ 0
  · simp only [attemptWithTape, bbsAttemptWithTape, dite_eq_left ok, bbsAttemptFromCoins,
      StateT.run_bind, StateT.run_pure, map_bind]
    refine EvalDistEq.trans ?_ ((project_lookup _ cache).bind_left _)
    rw [bind_map_left]
    refine EvalDistEq.rfl.bind fun z => ?_
    rw [map_pure]
    exact EvalDistEq.rfl
  · simp only [attemptWithTape, bbsAttemptWithTape, dite_eq_right ok, StateT.run_pure, map_pure]
    exact EvalDistEq.rfl

private theorem retries_project (cache : Table h) (n : Nat) :
    Prod.map id projectCache <$> (firstOrRetry (attempt h) n).run cache =ᵈ
      (firstOrRetry h.bbsWideAttempt n).run (projectCache cache) := by
  induction n generalizing cache with
  | zero => exact attempt_project h cache
  | succ n ih =>
    simp only [firstOrRetry, StateT.run, map_bind]
    refine EvalDistEq.trans ?_ ((attempt_project h cache).bind_left _)
    rw [bind_map_left]
    refine EvalDistEq.rfl.bind ?_
    rintro ⟨_ | b,c⟩
    · exact ih c
    · rw [map_pure]
      exact EvalDistEq.rfl

theorem bbs_project (cache : Table h) :
    Prod.map id projectCache <$> (bbs h).run cache =ᵈ h.bbsWideStage.run (projectCache cache) := by
  classical
  by_cases ok : ∀ j, h.bbsStatement.commitments j ≠ 0
  · simp only [bbs, bbsWideStage, ite_eq_left ok]
    exact retries_project h cache _
  · simp only [bbs, bbsWideStage, ite_eq_right ok, StateT.run_pure, map_pure]
    exact EvalDistEq.rfl

theorem date_project (cache : Table h) :
    Prod.map id projectCache <$> (date h).run cache =ᵈ h.dateStage.run (projectCache cache) := by
  simp only [date, dateStage, dateFromTape, StateT.run_bind, StateT.run_pure, map_bind]
  refine EvalDistEq.trans ?_ ((project_lookup _ cache).bind_left _)
  rw [bind_map_left]
  refine EvalDistEq.rfl.bind fun z => ?_
  rw [map_pure]
  exact EvalDistEq.rfl

theorem nym_project (cache : Table h) :
    Prod.map id projectCache <$> (nym h).run cache =ᵈ h.pseudonymStage.run (projectCache cache) := by
  simp only [nym, pseudonymStage, pseudonymFromSampler, StateT.run_bind, StateT.run_lift, bind_assoc,
    pure_bind, map_bind]
  refine EvalDistEq.rfl.bind fun mask => ?_
  by_cases hz : (Pseudonym.representation h.request.pedersen
      (h.pseudonymCfg.native h.pseudonymStatement) mask).2 = 0
  · simp only [pseudonymFromMask, hz, ↓reduceIte, StateT.run_pure, map_pure]
    exact EvalDistEq.rfl
  · simp only [pseudonymFromMask, hz, ↓reduceIte, StateT.run_bind, StateT.run_pure, map_bind]
    refine EvalDistEq.trans ?_ ((project_lookup _ cache).bind_left _)
    rw [bind_map_left]
    refine EvalDistEq.rfl.bind fun z => ?_
    rw [map_pure]
    exact EvalDistEq.rfl

theorem lastStage_project (cache : Table h) :
    Prod.map (Option.map Prod.fst) projectCache <$> (lastStage h).run cache =ᵈ
      h.deviceStage.run (projectCache cache) := by
  classical
  have law := (device_project h.deviceContext h.deviceWitness h.deviceCodec cache).map
    (fun o => (if SharedBitFSPrivacy.aborts o.view then none else some o.view, o.cache))
  rw [Functor.map_map] at law
  simp only [lastStage, StateT.run, Functor.map_map]
  refine EvalDistEq.trans ?_ law
  rw [← bind_pure_comp, ← bind_pure_comp]
  refine EvalDistEq.rfl.bind fun o => ?_
  by_cases ha : SharedBitFSPrivacy.aborts o.1.view <;>
    simp only [Prod.map_apply, projectOutput, ha, ↓reduceIte,
      Option.map_none, Option.map_some] <;> exact EvalDistEq.rfl

/-- Cache and result projection of the complete fixed-DATE-tape holder. -/
theorem holder_project (cache : Table h) :
    Prod.map (Option.map (forget h)) projectCache <$> (holder h).run cache =ᵈ
      (fourEntryHolderWideBbs h).run (projectCache cache) := by
  simp only [holder, fourEntryHolderWideBbs, fourStages, StateT.run, map_bind]
  refine EvalDistEq.trans ?_ ((bbs_project h cache).bind_left _)
  rw [bind_map_left]
  refine EvalDistEq.rfl.bind ?_
  rintro ⟨_ | b,c₁⟩
  · rw [map_pure]
    exact EvalDistEq.rfl
  change _ <$> ((date h).run c₁ >>= _) =ᵈ h.dateStage.run (projectCache c₁) >>= _
  rw [map_bind]
  refine EvalDistEq.trans ?_ ((date_project h c₁).bind_left _)
  rw [bind_map_left]
  refine EvalDistEq.rfl.bind ?_
  rintro ⟨d,c₂⟩
  rw [map_bind]
  refine EvalDistEq.trans ?_ ((nym_project h c₂).bind_left _)
  rw [bind_map_left]
  refine EvalDistEq.rfl.bind ?_
  rintro ⟨_ | p,c₃⟩
  · rw [map_pure]
    exact EvalDistEq.rfl
  rw [map_bind]
  refine EvalDistEq.trans ?_ ((lastStage_project h c₃).bind_left _)
  rw [bind_map_left]
  refine EvalDistEq.rfl.bind ?_
  rintro ⟨_ | v,c₄⟩ <;> rw [map_pure] <;> exact EvalDistEq.rfl

theorem holder_abort_le (x : BLSScalar) (admitted : h.Admitted x) (signerTail : ℝ≥0∞)
    (hDigest : ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
      let T := SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho
      let α := zeroRepresentativeMass (h.deviceContext.message T) h.deviceContext.digest
      (α + SignatureRetry.chordBudget * (1 - α)) ^ h.deviceContext.cap ≤ signerTail) :
    Pr{let z ← (holder h).run (fun _ => none)}[z.1 = none] ≤
      h.abortLoss signerTail + bbsAttemptSamplerLoss U N := by
  have bound := fourEntryHolderWideBbs_abort_le h x admitted signerTail hDigest
  have law := holder_project h (fun _ => none)
  change _ =ᵈ (fourEntryHolderWideBbs h).run (fun _ => none) at law
  rw [← law.prEvent_eq, prEvent_map] at bound
  simpa only [Prod.map_fst, Option.map_eq_none_iff] using bound

theorem holder_valid (hd : h.deviceWitness.d ≠ 0) (cache finish : Table h)
    (b : BbsStageOutput L N) (d : DateProof) (p : PmProof k) (v : h.DeviceView) (rs : List Held)
    (ho : (some (b,d,p,v,rs),finish) ∈ support ((holder h).run cache))
    {T : Fin h.deviceContext.stmt.commitments.length → TomPoint} {salt : DeviceSignatureSalt}
    {K : P256Point} {tr : TransferSelectionView BlsG1 TomPoint} {body : SharedBitLocalPrivacy.BodyView TomPoint}
    (hv : v = (T, some (salt,K,tr,body))) :
    List.Forall₂ (ValidHeld h.deviceContext.GT h.deviceContext.HT body.linked) body.rounds rs := by
  classical
  obtain ⟨_,_,c₃,_,_,_,hc⟩ := fourStages_some (bbs h) (fun _ => date h) (fun _ _ => nym h)
    (fun _ _ _ => lastStage h) cache finish b d p (v,rs) ho
  simp only [lastStage, StateT.run, support_map, Set.mem_image] at hc
  obtain ⟨⟨out,held⟩,hs,eq⟩ := hc
  by_cases ha : SharedBitFSPrivacy.aborts out.view
  · simp [ha] at eq
  simp only [ha, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at eq
  obtain ⟨⟨rfl,rfl⟩,_⟩ := eq
  exact device_valid h.deviceContext h.deviceWitness h.deviceCodec c₃ hd hs hv

/-- The actual wide BBS tape, retries and every exit cache also give support
at the existing uniform-field holder used to prove the registered checks. -/
theorem holder_support (cache finish : Table h) (a : PrivateOutput h)
    (ho : (some a,finish) ∈ support ((holder h).run cache)) :
    (some (forget h a), projectCache finish) ∈ support ((fourEntryHolder h).run (projectCache cache)) := by
  apply fourEntryHolderWideBbs_support_subset
  rw [← support_eq_of_evalDistEq (holder_project h cache), support_map]
  exact ⟨_, ho, rfl⟩

end DeviceBinding.AcceptedTranscript.G2.SeparatePA
