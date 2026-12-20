-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9SuccessfulRecord

/-! # The same G9 certificate with successful raw issuance and public BBS verification
The issuance signature need not equal the recovered one. The complete encoded
message vector, registered domain, public point and exact raw record agree. -/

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
local notation "Model" => BbsIssuerSetup.issuerModel (base.issuerSetup bp2) keyGen key sign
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

private abbrev CertSlots {n : Nat} (T : Fin n → Type) := (i : Fin n) → T i

local notation "Payload" => IssuanceCertificate Decorated (CertSlots Siblings)
  (Fin L → RawIssuerMessage) (List (BLSScalar × BLSScalar) × (Fin L → BLSScalar) × BlsG1 × BLSScalar)
  (CertSlots (fun p : Fin 3 => List (BLSScalar × BLSScalar) × Meaning.Wit (PairSocket.meaning X p)))
local notation "Observation" => RecoveryObservation Decorated K (Fin L → RawIssuerMessage) Nonce Payload
local notation "Observe" => recoveryObservation base date pm digest pairing bp2 messageHash keyGen
  key sign issuer point nondegenerate policy
local notation "Reader" => readIssuanceCertificate base date pm digest pairing bp2 messageHash
  keyGen key sign issuer point nondegenerate policy
local notation "Valid" => CertificateValid base date pm digest pairing bp2 messageHash keyGen key sign
  issuer point nondegenerate policy encodeNonce

local notation "Extract" => fourEntryCertificateExtractorFirstAccepting base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy




def Witnessed (z : Observation) : Prop :=
  ∃ c, z.certificate = some c ∧ c.original = z.original ∧
    Valid z.issuerKey z.issuances z.nonce c ∧ c.record ∈ z.issuances ∧ policy.admits c.record ∧
    (∃ sig, policy.issue Model z.issuerKey c.record = some sig) ∧
    c.bbs.2.1 = (fun i => policy.encode (c.record i)) ∧
    Credential.Bbs.publicEquation pairing bp2 base.generators (key z.issuerKey).publicKey.point
      (key z.issuerKey).domain c.bbs.2.1 c.bbs.2.2 ∧
    Sat X policy.encode (Disclosed ∘ Prod.fst) c.record c.original

local notation "Got" => Witnessed base date pm digest pairing bp2 messageHash
  keyGen key sign issuer point nondegenerate policy encodeNonce

omit [Fintype Nonce] in
theorem witnessed_iff (A : Adv) (q₁ q₂ : ℕ)
    (bound : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    {z : Observation × ℕ} (reached : z ∈ support (Extract A q₂)) :
    Got z.1 ↔ ∃ c, z.1.certificate = some c ∧ c.original = z.1.original ∧
      Valid z.1.issuerKey z.1.issuances z.1.nonce c := by
  constructor
  · rintro ⟨c,returned,original,valid,_⟩
    exact ⟨c,returned,original,valid⟩
  rintro ⟨c,returned,original,valid⟩
  have issued := (extraction_issued base date pm digest pairing bp2 messageHash keyGen key sign
    issuer point nondegenerate policy A q₁ q₂ bound reached).2
  obtain ⟨mem,adm,vec,pair,sat⟩ := certificate_publicBbs base date pm digest pairing bp2 messageHash
    keyGen key sign issuer point nondegenerate policy encodeNonce _ _ _ c valid
  exact ⟨c,returned,original,valid,mem,adm,issued c.record mem,vec,pair,sat⟩

theorem witnessedRecovery
    (injectiveNonce : Function.Injective encodeNonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (A : Adv) (q₁ q₂ : Nat)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← (Extract A q₂)}[Accepted z.1.issuerKey z.1.nonce z.1.original] =
      adv (fourSlotOriginalRawAcceptExp (deviceCodec base) V D p256_order_annihilates messageHash
        base.pedersen tomGT tomHT (fun _ => true) C P policy encodeNonce SlotNonce A) ∧
    Pr{let z ← (Extract A q₂)}[Accepted z.1.issuerKey z.1.nonce z.1.original ∧
      ¬ Got z.1] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
      ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) /
        Fintype.card Answer +
      FirstAccepting.B_FA X policy.encode policy.admits (Decorate A) (q₂ + 4) (Disclosed ∘ Prod.fst) ∧
    expRuns (Extract A q₂) ≤ (q₂ : ℝ≥0∞) + 9 := by
  obtain ⟨marginal,fail,cost⟩ := fourEntryJointRecoveryFirstAccepting base date pm digest pairing bp2
    messageHash keyGen key sign issuer point nondegenerate policy encodeNonce injectiveNonce
    checkedMap seedChecks deviceChecks A q₁ q₂ hq₁ hq₂
  refine ⟨marginal,le_trans (prEvent_mono_of_support _ _ _ ?_) fail,cost⟩
  intro z hz h
  exact ⟨h.1,fun v => h.2 ((witnessed_iff base date pm digest pairing bp2 messageHash keyGen key sign
    issuer point nondegenerate policy encodeNonce A q₁ q₂ hq₁ hz).mpr v)⟩

end DeviceBinding.AcceptedTranscript.G9
