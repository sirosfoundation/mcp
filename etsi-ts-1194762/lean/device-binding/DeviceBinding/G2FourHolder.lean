-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2BbsAbort
import DeviceBinding.G2DateSlot
import DeviceBinding.G2FourSequence
import DeviceBinding.G2IssuedVector
import DeviceBinding.G2PseudonymSampler
import Socket.Proofs.Priv.BbsDateAdmissibleInterval
import Pseudonym.UniformFiber

/-! # The registered four-entry honest holder on one mixed oracle cache -/

namespace DeviceBinding.AcceptedTranscript.G2

open BbsVectorPrivacy CanonicalFourSlot OracleComp OracleSpec Socket ENNReal

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

private abbrev DateProof := Agm.Range.Proof BLSScalar BlsG1

/-- The issued vector and wallet openings determine the BBS, DATE and PM
statements. The device context carries the ordered commitments for its limbs. -/
structure FourEntryHolderConfig (L N U k : Nat) (Tom : Type) (cfg : TransferConfig) where
  request : BbsPortRequest L N
  issued : HolderInputs L N
  plan : IndexPlan request issued.shown U
  signaturePoint : BlsG1
  signatureExponent : BLSScalar
  bbsRetries : Nat
  dateCfg : DateRangePortConfig N
  dateCyclic : Function.Bijective (fun r : BLSScalar => r • request.pedersen.Y1)
  dateTape : DateRange.Tape BLSScalar (Socket.BbsDate.Profile.intervalLast (dateWidth dateCfg))
  pseudonymCfg : PolynomialPseudonymPortConfig N k
  digest : BindingDigest
  nonce : PluginNonce
  deviceCodec : SharedBitWirePrivacy.PointEncoding BlsG1 Tom
  deviceContext : SharedBitLocalPrivacy.Context BlsG1 Tom cfg
  deviceWitness : SharedBitLocalPrivacy.Witness deviceContext

variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig}

/-- The probability budget for either of the two raw BBS randomizers being zero. -/
noncomputable def bbsRandomizerZeroLoss : ℝ≥0∞ := 2 / (blsOrder : ℝ≥0∞)

/-- The first BBS attempt charges both zero randomizers and all post-query zero checks. -/
noncomputable def bbsFirstAttemptLoss (U N : Nat) : ℝ≥0∞ :=
  bbsRandomizerZeroLoss + (bbsChallengeZeroLoss + bbsResponseZeroLoss U N)

/-- The native PM sampler's balance check uses a single 48-octet fibre bound. -/
noncomputable def pseudonymWideMaskLoss : ℝ≥0∞ :=
  (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) / fieldWordCount

private theorem bbsRawRandomizer_zero_le :
    Pr{let r ← $ᵗ (BLSScalar × BLSScalar)}[r.1 = 0 ∨ r.2 = 0] ≤ bbsRandomizerZeroLoss := by
  have hfst : Pr{let r ← $ᵗ (BLSScalar × BLSScalar)}[r.1 = 0] = (blsOrder : ℝ≥0∞)⁻¹ := by
    rw [SampleableType.prEvent_uniformSample_fst (β := BLSScalar) (fun x : BLSScalar => x = 0),
      SampleableType.prEvent_uniformSample_eq_singleton, ZMod.card]
  have hsnd : Pr{let r ← $ᵗ (BLSScalar × BLSScalar)}[r.2 = 0] = (blsOrder : ℝ≥0∞)⁻¹ :=
    (SampleableType.prEvent_uniformSample_equiv (Equiv.prodComm BLSScalar BLSScalar)
    (fun r => r.1 = 0)).trans hfst
  exact (prEvent_or_le _ _ _).trans_eq (by rw [hfst, hsnd, bbsRandomizerZeroLoss, div_eq_mul_inv, two_mul])

namespace FourEntryHolderConfig

variable (h : FourEntryHolderConfig L N U k Tom cfg)

abbrev DeviceReply := DeviceAnswer .sharedBit h.deviceContext.stmt.commitments.length cfg.reps cfg.bc
abbrev DeviceView := SharedBitLocalPrivacy.View BlsG1 Tom h.deviceContext.stmt.commitments.length
abbrev Cache := Socket.Cache Key (FieldWord × h.DeviceReply)
abbrev Output := BbsStageOutput L N × DateProof × Pseudonym.Proof BLSScalar k × h.DeviceView

def bbsStatement := h.issued.statement h.request h.plan

def bbsWitness := h.issued.witness h.request h.plan h.signaturePoint h.signatureExponent

def bbsBuilder : BbsStatementBuilder h.request h.bbsStatement where
  build := h.issued.fields h.request
  layout := h.issued.layout h.request h.plan
  abar _ := rfl
  bbar _ := rfl
  d _ := rfl

/-- A raw BBS attempt checks both sampled randomizers before any lookup. -/
noncomputable def bbsAttempt : ScalarRun h.DeviceReply (Option (BbsStageOutput L N)) := do
  let r ← StateT.lift ($ᵗ (BLSScalar × BLSScalar))
  if ok : r.1 ≠ 0 ∧ r.2 ≠ 0 then
    bbsFromSampler h.request h.bbsStatement h.bbsWitness h.bbsBuilder
      (bbsCoinsFromRandomizers U N (pure (⟨r.1, ok.1⟩, ⟨r.2, ok.2⟩)))
  else pure none

/-- Make one attempt and at most the configured number of additional attempts.
Only a rejection enters the next attempt, using the cache it actually left. -/
noncomputable def firstOrRetry {A Device : Type} (attempt : ScalarRun Device (Option A)) :
    Nat → ScalarRun Device (Option A)
  | 0 => attempt
  | n + 1 => fun cache => do
    let (a, next) ← attempt.run cache
    match a with
    | none => (firstOrRetry attempt n).run next
    | some a => pure (some a, next)

theorem firstOrRetry_abort_le {A Device : Type} (attempt : ScalarRun Device (Option A))
    (n : Nat) (cache : Socket.Cache Key (FieldWord × Device)) :
    Pr{let z ← (firstOrRetry attempt n).run cache}[z.1 = none] ≤
      Pr{let z ← attempt.run cache}[z.1 = none] := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    change Pr{let z ← attempt.run cache >>= fun (a, next) =>
      match a with
      | none => (firstOrRetry attempt n).run next
      | some a => pure (some a, next)}[z.1 = none] ≤ _
    refine prEvent_bind_le_prEvent_of_support _ _ (fun z : Option A × Socket.Cache Key (FieldWord × Device) =>
      z.1 = none) _ ?_
    rintro ⟨_ | a, next⟩ _ hn
    · exact (hn rfl).elim
    · simp

private theorem firstOrRetry_some {A Device : Type} (attempt : ScalarRun Device (Option A))
    (n : Nat) (start finish : Socket.Cache Key (FieldWord × Device)) (a : A)
    (supported : (some a, finish) ∈ support ((firstOrRetry attempt n).run start)) :
    ∃ entered, (some a, finish) ∈ support (attempt.run entered) := by
  induction n generalizing start with
  | zero => exact ⟨start, supported⟩
  | succ n ih =>
    change (some a, finish) ∈ support (attempt.run start >>= _) at supported
    rw [mem_support_bind_iff] at supported
    obtain ⟨⟨_ | a', next⟩, hs, hout⟩ := supported
    · exact ih next hout
    · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hout
      obtain ⟨rfl, rfl⟩ := hout
      exact ⟨start, hs⟩

/-- Reject an identity commitment before attempting BBS. The remaining
attempts all use the same common commitment vector. -/
noncomputable def bbsStage : ScalarRun h.DeviceReply (Option (BbsStageOutput L N)) := by
  classical
  exact if ∀ j, h.bbsStatement.commitments j ≠ 0 then firstOrRetry h.bbsAttempt h.bbsRetries else pure none

private theorem bbsStage_of_nonzero (commit : ∀ j, h.bbsStatement.commitments j ≠ 0) :
    h.bbsStage = firstOrRetry h.bbsAttempt h.bbsRetries := by
  classical
  exact ite_eq_left commit

private theorem bbsStage_of_zero (commit : ¬ ∀ j, h.bbsStatement.commitments j ≠ 0) :
    h.bbsStage = pure none := by
  classical
  exact ite_eq_right commit

theorem bbsStage_reachesAttempt (start finish : h.Cache) (b : BbsStageOutput L N)
    (supported : (some b, finish) ∈ support (h.bbsStage.run start)) :
    ∃ (entered : h.Cache) (r : Nonzero BLSScalar × Nonzero BLSScalar), (some b, finish) ∈ support
      ((bbsFromSampler h.request h.bbsStatement h.bbsWitness h.bbsBuilder
        (bbsCoinsFromRandomizers U N (pure r))).run entered) := by
  classical
  by_cases commit : ∀ j, h.bbsStatement.commitments j ≠ 0
  · have hs : (some b, finish) ∈ support ((firstOrRetry h.bbsAttempt h.bbsRetries).run start) := by
      simpa only [h.bbsStage_of_nonzero commit] using supported
    obtain ⟨cache, hc⟩ := firstOrRetry_some h.bbsAttempt h.bbsRetries start finish b hs
    simp only [bbsAttempt, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hc
    obtain ⟨r, _, hc⟩ := hc
    by_cases ok : r.1 ≠ 0 ∧ r.2 ≠ 0
    · exact ⟨cache, (⟨r.1, ok.1⟩, ⟨r.2, ok.2⟩), by simpa [ok] using hc⟩
    · simp [ok] at hc
  · simp [h.bbsStage_of_zero commit] at supported

/-- A returned stage statement carries the builder's exact disclosures,
commitments and issuer domain from one real full-vector first message. -/
theorem bbsStage_fields (start finish : h.Cache) (b : BbsStageOutput L N)
    (supported : (some b, finish) ∈ support (h.bbsStage.run start)) :
    ∃ a : Announcements BlsG1 N, b.1 = h.issued.fields h.request a := by
  obtain ⟨entered, r, hr⟩ := h.bbsStage_reachesAttempt start finish b supported
  exact bbsFromSampler_fields h.request h.bbsStatement h.bbsWitness h.bbsBuilder
    (bbsCoinsFromRandomizers U N (pure r)) entered finish b hr

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT] in
/-- The selected BBS attempt verified with the raw reply in its exit cache. -/
theorem bbsStage_some (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)
    (bp : pd.bp2 = h.bbsStatement.bp₂) (pk : pd.W = h.bbsStatement.pk)
    (x : BLSScalar) (rel : Related h.bbsStatement x h.bbsWitness)
    (start finish : h.Cache) (b : BbsStageOutput L N)
    (supported : (some b, finish) ∈ support (h.bbsStage.run start)) :
    ∃ answer, finish (scalarKey 0 (bbsPortPayload h.request b.1 (bbsPortFirstMsg h.request b.1 b.2))) = some answer ∧
      (bbsPortFs h.request pd).accepts b.1 b.2 (bbsScalarView answer.1) = true := by
  obtain ⟨entered, r, hr⟩ := h.bbsStage_reachesAttempt start finish b supported
  exact (bbsFromSampler_support h.request h.bbsStatement h.bbsWitness h.bbsBuilder
    pd bp pk x rel (bbsCoinsFromRandomizers U N (pure r)) entered hr).1 b.1 b.2 rfl

/-- On the empty cache, the actual first raw attempt incurs its pre-query
zero-randomizer loss and the fresh post-query full-vector loss. -/
theorem bbsAttempt_empty_abort_le (x : BLSScalar) (rel : Related h.bbsStatement x h.bbsWitness)
    (commit : ∀ j, h.bbsStatement.commitments j ≠ 0) :
    Pr{let z ← h.bbsAttempt.run (fun _ => none)}[z.1 = none] ≤ bbsFirstAttemptLoss U N := by
  classical
  simp only [bbsAttempt, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun r : BLSScalar × BLSScalar => r.1 = 0 ∨ r.2 = 0)
    _ (ε := bbsChallengeZeroLoss + bbsResponseZeroLoss U N) ?_).trans
    (add_le_add bbsRawRandomizer_zero_le le_rfl)
  intro r _ hGood
  have ok : r.1 ≠ 0 ∧ r.2 ≠ 0 := ⟨fun hz => hGood (.inl hz), fun hz => hGood (.inr hz)⟩
  simpa only [dite_eq_left ok] using
    bbsFromSampler_fresh_abort_le_of_randomizers (Device := h.DeviceReply)
      h.request h.bbsStatement h.bbsWitness h.bbsBuilder x rel commit (fun _ => none) (fun _ => rfl)
      (pure (⟨r.1, ok.1⟩, ⟨r.2, ok.2⟩))

/-- Additional BBS retries cannot change a first successful output to failure.
The bound therefore needs freshness only for the first attempt. -/
theorem bbsStage_empty_abort_le (x : BLSScalar) (rel : Related h.bbsStatement x h.bbsWitness)
    (commit : ∀ j, h.bbsStatement.commitments j ≠ 0) :
    Pr{let z ← h.bbsStage.run (fun _ => none)}[z.1 = none] ≤ bbsFirstAttemptLoss U N :=
by
  classical
  rw [h.bbsStage_of_nonzero commit]
  exact (firstOrRetry_abort_le h.bbsAttempt h.bbsRetries _).trans (h.bbsAttempt_empty_abort_le x rel commit)

def dateStatement := h.issued.core.dateStatement h.request.pedersen h.dateCfg h.digest h.nonce

def dateOpening := h.issued.core.opening h.dateCfg.position

noncomputable def dateStage : ScalarRun h.DeviceReply DateProof :=
  dateFromTape h.dateCfg h.request.pedersen h.dateStatement h.dateCyclic h.dateOpening h.dateTape

def pseudonymStatement := h.issued.core.pseudonymStatement h.request.pedersen h.pseudonymCfg h.digest h.nonce

def pseudonymOpenings := h.issued.core.pseudonymOpenings h.pseudonymCfg

noncomputable def pseudonymStage : ScalarRun h.DeviceReply (Option (Pseudonym.Proof BLSScalar k)) :=
  pseudonymFromSampler h.pseudonymCfg h.request.pedersen h.pseudonymStatement h.pseudonymOpenings
    (registeredPseudonymWideMask k)

variable [AddCommGroup Tom] [Module TomScalar Tom]

/-- Run the actual device prover, retaining the mixed cache and the typed view
exactly when the signer and transfer stages both succeeded. -/
noncomputable def deviceStage : ScalarRun h.DeviceReply (Option h.DeviceView) := by
  classical
  exact fun cache => (fun o => (if SharedBitFSPrivacy.aborts o.view then none else some o.view, o.cache)) <$>
    SharedBitWirePrivacy.realMixed h.deviceCodec h.deviceContext h.deviceWitness cache

theorem deviceStage_some (cache finish : h.Cache) (view : h.DeviceView)
    (supported : (some view, finish) ∈ support (h.deviceStage.run cache)) :
    ∃ o ∈ support (SharedBitWirePrivacy.realMixed h.deviceCodec h.deviceContext h.deviceWitness cache),
      o.view = view ∧ o.cache = finish ∧ ¬ SharedBitFSPrivacy.aborts o.view := by
  classical
  change (some view, finish) ∈ support ((fun o =>
    (if SharedBitFSPrivacy.aborts o.view then none else some o.view, o.cache)) <$>
      SharedBitWirePrivacy.realMixed h.deviceCodec h.deviceContext h.deviceWitness cache) at supported
  rw [support_map] at supported
  obtain ⟨o, ho, hout⟩ := supported
  by_cases habort : SharedBitFSPrivacy.aborts o.view
  · simp [habort] at hout
  · simp only [habort, ite_false, Prod.mk.injEq, Option.some.injEq] at hout
    exact ⟨o, ho, hout.1, hout.2, habort⟩

/-- A device-stage failure is exactly an absent signer or a failed transfer
selection in the native mixed view. -/
theorem deviceStage_abort_le (cache : h.Cache) (hm : ∀ j, h.deviceWitness.m j < 2 ^ cfg.bx)
    (signerTail : ℝ≥0∞)
    (hRetry : ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
      SharedBitLocalPrivacy.retryFailure h.deviceContext h.deviceWitness
        (SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho) ^ h.deviceContext.cap ≤ signerTail) :
    Pr{let z ← h.deviceStage.run cache}[z.1 = none] ≤ signerTail +
      (((h.deviceContext.stmt.commitments.length * cfg.reps : Nat) : ℝ≥0∞) * transferMaskLoss cfg) ^
        h.deviceContext.sets := by
  classical
  change Pr{let z ← (fun o => (if SharedBitFSPrivacy.aborts o.view then none else some o.view, o.cache)) <$>
    SharedBitWirePrivacy.realMixed h.deviceCodec h.deviceContext h.deviceWitness cache}[z.1 = none] ≤ _
  rw [prEvent_map, prEvent_congr _ _ (fun o => SharedBitFSPrivacy.aborts o.view) (fun o => ?_)]
  · exact SharedBitWirePrivacy.realMixed_abort_le h.deviceCodec h.deviceContext h.deviceWitness cache hm signerTail hRetry
  · by_cases abort : SharedBitFSPrivacy.aborts o.view <;> simp [abort]

/-- The device's limb entries reuse the exact ordered BBS openings at the
registered device positions. -/
structure DeviceMatches (positions : Fin h.deviceContext.stmt.commitments.length → Fin N) : Prop where
  generators : h.deviceContext.Y0 = h.request.pedersen.Y0 ∧ h.deviceContext.Y1 = h.request.pedersen.Y1
  commitments : ∀ j, h.deviceContext.stmt.commitments.get j = h.issued.core.points h.request.pedersen (positions j)
  messages : ∀ j, h.deviceWitness.m j = (h.issued.core.opening (positions j)).1.val
  openings : ∀ j, h.deviceWitness.s j = (h.issued.core.opening (positions j)).2

/-- Admission is on the signed vector, the registered slot witnesses and the
same selected openings. Identity BBS commitments are outside this scope. -/
structure Admitted (issuerExponent : BLSScalar) : Prop where
  related : Related h.bbsStatement issuerExponent h.bbsWitness
  signedPositions : h.issued.core.signedIndex = h.request.indexes
  nonzeroCommitments : ∀ j, h.bbsStatement.commitments j ≠ 0
  dateLower : h.dateCfg.lo ≤ h.dateOpening.1.val
  dateUpper : h.dateOpening.1.val ≤ h.dateCfg.hi
  pseudonym : Pseudonym.ValidWitness h.request.pedersen (h.pseudonymCfg.native h.pseudonymStatement) h.pseudonymOpenings
  deviceMatches : ∃ positions, h.DeviceMatches positions
  device : SharedBitLocalPrivacy.Admitted h.deviceContext h.deviceWitness

/-- Sum of the concrete BBS, PM and shared-bit device failure budgets. -/
noncomputable def abortLoss (signerTail : ℝ≥0∞) : ℝ≥0∞ :=
  bbsFirstAttemptLoss U N + (pseudonymWideMaskLoss + (signerTail +
    (((h.deviceContext.stmt.commitments.length * cfg.reps : Nat) : ℝ≥0∞) * transferMaskLoss cfg) ^
      h.deviceContext.sets))

end FourEntryHolderConfig

variable [AddCommGroup Tom] [Module TomScalar Tom]

/-- The registered typed wallet runs all four actual stages on one shared cache.
Each successful stage passes its actual resulting state to the next. -/
noncomputable def fourEntryHolder (h : FourEntryHolderConfig L N U k Tom cfg) :
    ScalarRun h.DeviceReply (Option h.Output) :=
  fourStages h.bbsStage (fun _ => h.dateStage) (fun _ _ => h.pseudonymStage) (fun _ _ _ => h.deviceStage)

theorem fourEntryHolder_some (h : FourEntryHolderConfig L N U k Tom cfg) (start finish : h.Cache)
    (b : BbsStageOutput L N) (d : DateProof) (p : Pseudonym.Proof BLSScalar k) (e : h.DeviceView)
    (supported : (some (b, d, p, e), finish) ∈ support ((fourEntryHolder h).run start)) :
    ∃ c₁ c₂ c₃, (some b, c₁) ∈ support (h.bbsStage.run start) ∧ (d, c₂) ∈ support (h.dateStage.run c₁) ∧
      (some p, c₃) ∈ support (h.pseudonymStage.run c₂) ∧ (some e, finish) ∈ support (h.deviceStage.run c₃) :=
  fourStages_some _ _ _ _ start finish b d p e supported

/-- Probability of the actual typed holder returning no four-entry tuple.
The signer premise bounds the reached-state retry tail under its fixed digest
policy. DATE is total; PM and device are bounded at every reached cache. -/
theorem fourEntryHolder_abort_le_of_retry (h : FourEntryHolderConfig L N U k Tom cfg)
    (issuerExponent : BLSScalar) (admitted : h.Admitted issuerExponent) (signerTail : ℝ≥0∞)
    (hRetry : ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
      SharedBitLocalPrivacy.retryFailure h.deviceContext h.deviceWitness
        (SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho) ^ h.deviceContext.cap ≤ signerTail) :
    Pr{let z ← (fourEntryHolder h).run (fun _ => none)}[z.1 = none] ≤ h.abortLoss signerTail := by
  unfold fourEntryHolder FourEntryHolderConfig.abortLoss
  refine fourStages_abort_le _ _ _ _ _ _ _ _
    (h.bbsStage_empty_abort_le issuerExponent admitted.related admitted.nonzeroCommitments) ?_ ?_
  · intro _ _ _ _ cache _
    exact registeredPseudonymWideMask_abort_le h.pseudonymCfg h.request.pedersen h.pseudonymStatement
      h.pseudonymOpenings admitted.pseudonym cache
  · intro _ _ _ _ _ _ _ cache _
    exact h.deviceStage_abort_le cache admitted.device.limbed signerTail hRetry

/-- The conditional signer contribution can be bounded using only the actual
fraction of unusable salted messages at each Tom state. -/
theorem fourEntryHolder_abort_le (h : FourEntryHolderConfig L N U k Tom cfg)
    (issuerExponent : BLSScalar) (admitted : h.Admitted issuerExponent) (signerTail : ℝ≥0∞)
    (hDigest : ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
      let T := SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho
      let α := zeroRepresentativeMass (h.deviceContext.message T) h.deviceContext.digest
      (α + SignatureRetry.chordBudget * (1 - α)) ^ h.deviceContext.cap ≤ signerTail) :
    Pr{let z ← (fourEntryHolder h).run (fun _ => none)}[z.1 = none] ≤ h.abortLoss signerTail :=
  fourEntryHolder_abort_le_of_retry h issuerExponent admitted signerTail (fun rho =>
    (SharedBitLocalPrivacy.cappedRetryFailure_le h.deviceContext h.deviceWitness admitted.device.secretNonzero
      (SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho)).trans (hDigest rho))

/-- When the common commitments are prepared using fresh uniform opening
blindings, their initial identity check costs at most one inverse field order per row. -/
theorem uniformOpening_commitment_abort_le (core : CoreOpenings L N) (pg : PedGens BlsG1)
    (hY : pg.Y1 ≠ 0) :
    Pr{let blindings ← $ᵗ (Fin N → BLSScalar)}[∃ i, ({ core with blindings }).points pg i = 0] ≤
      (N : ℝ≥0∞) / blsOrder := by
  classical
  refine (prEvent_mono _ _
    (fun blindings => ∃ i ∈ (Finset.univ : Finset (Fin N)), ({ core with blindings }).points pg i = 0)
    (fun _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ _, hi⟩)).trans ?_
  refine (prEvent_exists_finset_le_card_mul _ _ _ (ε := (blsOrder : ℝ≥0∞)⁻¹) (fun i _ => ?_)).trans_eq ?_
  · let row : (Fin N → BLSScalar) →ₗ[BLSScalar] BlsG1 := (LinearMap.proj i).smulRight pg.Y1
    have hDir : row (fun _ => 1) ≠ 0 := by
      change (1 : BLSScalar) • pg.Y1 ≠ 0
      simpa only [one_smul] using hY
    rw [prEvent_congr _ _ (fun blindings => row blindings = -(core.messages (core.signedIndex i) • pg.Y0))
      (fun blindings => ?_)]
    · simpa only [ZMod.card] using Pseudonym.uniform_linear_fiber_le row (fun _ => 1) hDir
        (-(core.messages (core.signedIndex i) • pg.Y0))
    · change core.messages (core.signedIndex i) • pg.Y0 + blindings i • pg.Y1 = 0 ↔
        blindings i • pg.Y1 = -(core.messages (core.signedIndex i) • pg.Y0)
      rw [add_comm]
      exact add_eq_zero_iff_eq_neg
  · simp [div_eq_mul_inv]

/-- The same actual holder can follow a randomized preparation of its common
openings. Charge the preparation's identity event once at the outer boundary,
then apply the reached-state bound to each configuration that passes it. -/
theorem fourEntryHolder_prepared_abort_le (prepare : ProbComp (FourEntryHolderConfig L N U k Tom cfg))
    (issuerExponent : BLSScalar) (signerTail budget : ℝ≥0∞)
    (admitted : ∀ h ∈ support prepare, (∀ j, h.bbsStatement.commitments j ≠ 0) → h.Admitted issuerExponent)
    (retry : ∀ h ∈ support prepare, ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
      SharedBitLocalPrivacy.retryFailure h.deviceContext h.deviceWitness
        (SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho) ^ h.deviceContext.cap ≤ signerTail)
    (loss : ∀ h ∈ support prepare, h.abortLoss signerTail ≤ budget) :
    Pr{let aborted ← prepare >>= fun h => (fun z => z.1.isNone) <$> ((fourEntryHolder h).run (fun _ => none))}[aborted = true] ≤ Pr{let h ← prepare}[∃ i, h.bbsStatement.commitments i = 0] + budget := by
  refine prEvent_bind_le_prEvent_add_of_support prepare _ (fun h => ∃ i, h.bbsStatement.commitments i = 0) _ ?_
  intro h hs hCommit
  rw [prEvent_map, prEvent_congr _ _ (fun z => z.1 = none) (fun z => ?_)]
  · exact (fourEntryHolder_abort_le_of_retry h issuerExponent (admitted h hs (fun j hj => hCommit ⟨j, hj⟩))
      signerTail (retry h hs)).trans (loss h hs)
  · cases z.1 <;> simp

end DeviceBinding.AcceptedTranscript.G2
