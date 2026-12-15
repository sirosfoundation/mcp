-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9Threshold
import DeviceBinding.FirstAcceptingLimited

/-! Operational cutoff preserving the original for joint recovery in the logical mixed oracle. -/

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

private abbrev CountSlots {n : Nat} (T : Fin n → Type) := (i : Fin n) → T i

local notation "Payload" => IssuanceCertificate Decorated (CountSlots Siblings)
  (Fin L → RawIssuerMessage) (List (BLSScalar × BLSScalar) × (Fin L → BLSScalar) × BlsG1 × BLSScalar)
  (CountSlots (fun p : Fin 3 => List (BLSScalar × BLSScalar) × Meaning.Wit (PairSocket.meaning X p)))
local notation "Observation" => RecoveryObservation Decorated K (Fin L → RawIssuerMessage) Nonce Payload
local notation "Observe" => recoveryObservation base date pm digest pairing bp2 messageHash keyGen
  key sign issuer point nondegenerate policy
local notation "Reader" => readIssuanceCertificate base date pm digest pairing bp2 messageHash
  keyGen key sign issuer point nondegenerate policy
local notation "Valid" => CertificateValid base date pm digest pairing bp2 messageHash keyGen key sign
  issuer point nondegenerate policy encodeNonce

local notation "Extract" => fourEntryCertificateExtractorFirstAccepting base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy



/-- Run once to retain the original. Limit all sibling searches together
to n additional calls. No overflow branch computes the missing suffix. -/
noncomputable def limitedRecovery (A : Adv) (q₂ n : Nat) :
    ProbComp (Observation × Nat) := do
  let k ← (I).keyGen
  let (st, σ, log) ← (simulateQ (phase1Impl (gameIssue policy.encode policy.admits k))
    (A.phase1 ((I).pk k))).run ((fun _ => none), [])
  let nonce ← $ᵗ Nonce
  (fun r => (Observe (r.1.1, k, log, nonce, r.1.2), r.2)) <$>
    (FirstAccepting.RunLimit.extractLimited S (X).slot (q₂ + 4) n
      (phase2Prover (Decorate A) st σ nonce))

local notation "Limited" => limitedRecovery base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy

def cutObservation {OutT KeyT MsgT NonceT CertT : Type} (T : ℕ) (z : RecoveryObservation OutT KeyT MsgT NonceT CertT × ℕ) :=
  if T < z.2 then ({z.1 with certificate := none},T) else z

omit [Fintype Nonce] in
theorem limitedRecovery_law (A : Adv) (q₂ n : Nat) :
    Limited A q₂ n =ᵈ cutObservation (n+1) <$> Extract A q₂ := by
  simp only [limitedRecovery, fourEntryCertificateExtractorFirstAccepting,
    realLayoutRecoveryFirstAccepting, map_bind, Functor.map_map]
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  rintro ⟨st, σ, log⟩
  apply EvalDistEq.bind_right
  intro nonce
  have law := FirstAccepting.RunLimit.limited_law S (X).slot (q₂+4) n
    (phase2Prover (Decorate A) st σ nonce)
  refine EvalDistEq.trans (law.map _) ?_
  rw [Functor.map_map]
  refine EvalDistEq.of_forall_prEvent_eq fun pred => ?_
  rw [prEvent_map, prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z _ => ?_
  dsimp only [Function.comp_apply, FirstAccepting.RunLimit.keepOriginal, cutObservation]
  split <;> rfl

/-- All counters satisfy the bound. The remaining advantage terms refer
to the original uncapped reduction games. -/
theorem fourEntryFirstAccepting_capped
    (injectiveNonce : Function.Injective encodeNonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (n : ℕ) (A : Adv) (q₁ q₂ : Nat)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← (Limited A q₂ n)}[Accepted z.1.issuerKey z.1.nonce z.1.original] =
      adv (fourSlotOriginalRawAcceptExp (deviceCodec base) V D p256_order_annihilates messageHash
        base.pedersen tomGT tomHT (fun _ => true) C P policy encodeNonce SlotNonce A) ∧
    Pr{let z ← (Limited A q₂ n)}[Accepted z.1.issuerKey z.1.nonce z.1.original ∧
      ¬ (∃ c, z.1.certificate = some c ∧ c.original = z.1.original ∧
        Valid z.1.issuerKey z.1.issuances z.1.nonce c)] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
      ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) /
        Fintype.card Answer +
      FirstAccepting.B_FA X policy.encode policy.admits (Decorate A) (q₂ + 4) (Disclosed ∘ Prod.fst) +
      ((q₂ : ℝ≥0∞) + 9) / ((n+1 : ℕ) : ℝ≥0∞) ∧
    ∀ z ∈ support (Limited A q₂ n), z.2 ≤ n+1 := by
  obtain ⟨marginal, loss, _⟩ := fourEntryFirstAccepting_threshold base date pm digest pairing bp2
    messageHash keyGen key sign issuer point nondegenerate policy encodeNonce injectiveNonce
    checkedMap seedChecks deviceChecks (n+1) (by omega) A q₁ q₂ hq₁ hq₂ (profile := profile)
  have law := limitedRecovery_law base date pm digest pairing bp2 messageHash keyGen key sign
    issuer point nondegenerate policy A q₂ n (profile := profile)
  refine ⟨?_,?_,?_⟩
  · rw [law.prEvent_eq,prEvent_map,← marginal]
    refine prEvent_congr_of_support _ _ _ fun z _ => ?_
    dsimp only [cutObservation]
    split <;> rfl
  · rw [law.prEvent_eq,prEvent_map]
    refine le_trans (prEvent_mono _ _ _ ?_) loss
    rintro z ⟨ha,hc⟩
    by_cases h : n+1 < z.2
    · exact ⟨by simpa only [cutObservation, ite_eq_left h] using ha, fun yes => (not_le.mpr h) yes.1⟩
    · simp only [cutObservation, ite_eq_right h] at ha hc
      exact ⟨ha,fun yes => hc yes.2⟩
  · rw [support_eq_of_evalDistEq law,support_map]
    rintro _ ⟨z,_,rfl⟩
    dsimp only [cutObservation]
    split <;> first | exact le_rfl | omega

end DeviceBinding.AcceptedTranscript.G9
