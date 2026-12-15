-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9CertificateSatisfaction

/-! First-accepting recovery implies the actual existential unforgeability bound. -/

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)
variable (digest : ByteArray → BindingDigest)
local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile} (messageHash : ByteArray → P256Scalar)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable {Nonce : Type} [SampleableType Nonce] [Fintype Nonce]
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

local notation "R" => originalScalarReads base date pm digest
local notation "V" => registeredScalarPorts base pairing bp2 O W date pm R
local notation "D" => runtimeDevicePort base O
local notation "C" => runtimeBbsCorePort base pairing bp2 O W keyGen key sign issuer point nondegenerate
local notation "P" => registeredPlugins base pairing bp2 O W date pm R
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "Decorated" => Output × (Fin 4 → Answer)
local notation "S" => setting (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true)
local notation "X" => socket (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true) C P
local notation "I" => BbsIssuerSetup.issuerModel (base.issuerSetup bp2) keyGen key sign
local notation "SlotNonce" => registeredSlotNonce base pairing bp2 O W date pm R
local notation "Binds" => directNonce encodeNonce SlotNonce
local notation "Disclosed" => runtimeRawDisclosed base O policy
local notation "Adv" => UnfAdv Key Answer BLSScalar BlsG1 RawIssuerMessage Nonce Output
  (ConfiguredBbsPublicKey (base.issuerSetup bp2)) L
local notation "Decorate" => decorateOriginalUnforgeAdv (keys (deviceCodec base) V D)
local notation "Siblings" => (fun i : Fin 4 => Proof (profile := profile) (deviceCodec base) V i)
local notation "Recovered" => K × List (Fin L → RawIssuerMessage) × Nonce × ExtOut Decorated Siblings
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (policy.encode (M (base.layout.layout.limbsSignedIndex j)))))

local notation "Accepted" => realLayoutOriginalAccepted (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate encodeNonce
local notation "Original" => fourSlotOriginalRawAcceptExp (profile := profile) (deviceCodec base) V D
  p256_order_annihilates messageHash base.pedersen tomGT tomHT (fun _ => true) C P policy encodeNonce SlotNonce

private abbrev ObservedSlots {n : Nat} (T : Fin n → Type) := (i : Fin n) → T i

local notation "Payload" => IssuanceCertificate Decorated (ObservedSlots Siblings)
  (Fin L → RawIssuerMessage) (List (BLSScalar × BLSScalar) × (Fin L → BLSScalar) × BlsG1 × BLSScalar)
  (ObservedSlots (fun p : Fin 3 => List (BLSScalar × BLSScalar) × Meaning.Wit (PairSocket.meaning X p)))
local notation "Observation" => RecoveryObservation Decorated K (Fin L → RawIssuerMessage) Nonce Payload
local notation "Observe" => recoveryObservation base date pm digest pairing bp2 messageHash keyGen
  key sign issuer point nondegenerate policy
local notation "Reader" => readIssuanceCertificate base date pm digest pairing bp2 messageHash
  keyGen key sign issuer point nondegenerate policy
local notation "Valid" => CertificateValid base date pm digest pairing bp2 messageHash keyGen key sign
  issuer point nondegenerate policy encodeNonce

local notation "Extract" => fourEntryCertificateExtractorFirstAccepting base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy


local notation "Tuple" => K × List (Fin L → RawIssuerMessage) × Nonce × Decorated

/-- The original public experiment, retaining the inputs of its final score. -/
noncomputable def originalTrace (A : Adv) : ProbComp Tuple := do
  let k ← (I).keyGen
  let (st, cache, log) ← (simulateQ (phase1Impl (gameIssue policy.encode policy.admits k))
    (A.phase1 ((I).pk k))).run ((fun _ => none), [])
  let n ← $ᵗ Nonce
  let (o, afterWallet) ← (simulateQ roImpl (A.phase2 st n)).run cache
  let (answers, _) ← (simulateQ roImpl (collectMixed (fun i => keys (deviceCodec base) V D i o))).run afterWallet
  pure (k, log, n, o, answers)

local notation "Trace" => originalTrace (profile := profile) base date pm digest pairing bp2
  keyGen key sign policy

omit [Fintype Nonce] in
/-- Preserve the whole joint marginal, including the original successful
log on rejection, abort and exhaustion of the sibling search. -/
theorem firstAccepting_originalTrace (A : Adv) (q₂ : Nat)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    (fun z => (z.1.issuerKey,z.1.issuances,z.1.nonce,z.1.original)) <$> (Extract A q₂) =ᵈ Trace A := by
  simp only [fourEntryCertificateExtractorFirstAccepting, realLayoutRecoveryFirstAccepting,
    originalTrace, map_bind, Functor.map_map]
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  rintro ⟨st, σ, log⟩
  apply EvalDistEq.bind_right
  intro nonce
  have budget := decorateOriginalUnforgeAdv_queryBound (keys (deviceCodec base) V D) A q₂ hq₂ st nonce
  have remaining := isQueryBoundP_cacheFirst σ ((Decorate A).phase2 st nonce) (q₂ + 4)
    ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp budget)
  have center := FirstAccepting.extractWithCenter_phase2 S (X).slot
    σ ((Decorate A).phase2 st nonce) (q₂ + 4)
    ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp remaining)

  have observed := EvalDistEq.map center (fun o => (k, log, nonce, o))
  simp only [Functor.map_map] at observed
  refine observed.trans ?_
  have same :
      ((fun z : Decorated × Cache Key Answer => (k, log, nonce, z.1)) <$>
        (simulateQ roImpl ((Decorate A).phase2 st nonce)).run σ) =
      (do
        let (o, afterWallet) ← (simulateQ roImpl (A.phase2 st nonce)).run σ
        let (answers, _) ← (simulateQ roImpl (collectMixed (fun i => keys (deviceCodec base) V D i o))).run afterWallet
        pure (k, log, nonce, o, answers)) := by
    simp only [decorateOriginalUnforgeAdv, simulateQ_bind, StateT.run_bind, simulateQ_pure,
      StateT.run_pure, map_bind, map_pure]
  rw [same]
  apply EvalDistEq.bind_right
  rintro ⟨o,h⟩
  apply EvalDistEq.bind_right
  rintro ⟨a,t⟩
  exact EvalDistEq.refl _

local notation "Raw" => fourSlotOriginalRawUnforgeExp (profile := profile) (deviceCodec base) V D
  p256_order_annihilates messageHash base.pedersen tomGT tomHT (fun _ => true) C P policy
  encodeNonce SlotNonce Disclosed

open Classical in
/-- Score the original accepted presentation against all successful raw records. -/
theorem fourEntryFirstAccepting_unforge
    (injectiveNonce : Function.Injective encodeNonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (A : Adv) (q₁ q₂ : Nat)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (Raw A) ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
      ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) /
        Fintype.card Answer +
      FirstAccepting.B_FA X policy.encode policy.admits (Decorate A) (q₂ + 4) (Disclosed ∘ Prod.fst) := by
  let win : Tuple → Prop := fun z => Accepted z.1 z.2.2.1 z.2.2.2 ∧
    ¬ ∃ M ∈ z.2.1, Sat X policy.encode (Disclosed ∘ Prod.fst) M z.2.2.2
  have law : adv (Raw A) = Pr{let z ← (Trace A)}[win z] := by
    have eq : Raw A = (fun z => decide (win z)) <$> Trace A := by
      simp only [fourSlotOriginalRawUnforgeExp, originalTrace, map_bind, map_pure]
      refine bind_congr fun k => bind_congr ?_
      rintro ⟨st, cache, log⟩
      refine bind_congr fun n => bind_congr ?_
      rintro ⟨o,afterWallet⟩
      refine bind_congr ?_
      rintro ⟨answers,afterVerifier⟩
      congr 1
      apply decide_eq_decide.mpr
      simp only [win, realLayoutOriginalAccepted, and_assoc]
    rw [eq, adv, prEvent_map]
    simp
  rw [law, ← (firstAccepting_originalTrace base date pm digest pairing bp2 messageHash
    keyGen key sign issuer point nondegenerate policy A q₂ hq₂ (profile := profile)).prEvent_eq win,
    prEvent_map]
  have loss := (fourEntryFirstAccepting_recordSat base date pm digest pairing bp2 messageHash
    keyGen key sign issuer point nondegenerate policy encodeNonce injectiveNonce
    checkedMap seedChecks deviceChecks A q₁ q₂ hq₁ hq₂ (profile := profile)).2.1
  refine le_trans (prEvent_mono _ _ _ ?_) loss
  rintro z ⟨acc, miss⟩
  refine ⟨acc, ?_⟩
  rintro ⟨c, _, _, _, mem, _, sat⟩
  exact miss ⟨_,mem,sat⟩

end DeviceBinding.AcceptedTranscript.G9
