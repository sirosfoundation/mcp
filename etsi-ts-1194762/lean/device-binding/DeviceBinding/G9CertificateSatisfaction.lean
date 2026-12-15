-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9FirstAcceptingRecovery

/-! The exact successful record in a G9 certificate satisfies the socket predicate. -/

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


omit [SampleableType Nonce] [Fintype Nonce] in
/-- The selected record itself satisfies the original presentation, with the
exact three returned witnesses. The registered socket wires all its parsed outputs. -/
theorem certificateValid_sat (k : K) (log : List (Fin L → RawIssuerMessage)) (n : Nonce)
    (c : Payload) (valid : Valid k log n c) :
    c.record ∈ log ∧ policy.admits c.record ∧ Sat X policy.encode (Disclosed ∘ Prod.fst)
      c.record c.original := by
  obtain ⟨_, _, _, mem, adm, disc, vec, _, _, opens, _, plugins, _⟩ := valid
  have hw := registeredSocket_wired base pairing bp2 O W date pm R messageHash (fun _ => true)
    keyGen key sign issuer point nondegenerate (profile := profile)
  have ok : (S).ok c.original = true := by rfl
  refine ⟨mem, adm, disc, fun p => ?_⟩
  obtain ⟨_, ops, vals, rel⟩ := plugins p
  refine ⟨(c.plugins p).1, (c.plugins p).2, ?_, ?_, rel⟩
  · rw [vec] at vals
    exact vals
  · rw [(hw _ ok p).2, ops]
    exact forall₂_wire opens (hw _ ok p).1

/-- Keep the full bad event on the same experiment. Require both the original
certificate check and satisfaction by its selected raw issuance. -/
theorem fourEntryFirstAccepting_recordSat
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
      ¬ ∃ c, z.1.certificate = some c ∧ c.original = z.1.original ∧
        Valid z.1.issuerKey z.1.issuances z.1.nonce c ∧
        c.record ∈ z.1.issuances ∧ policy.admits c.record ∧
        Sat X policy.encode (Disclosed ∘ Prod.fst) c.record z.1.original] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
      ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) /
        Fintype.card Answer +
      FirstAccepting.B_FA X policy.encode policy.admits (Decorate A) (q₂ + 4) (Disclosed ∘ Prod.fst) ∧
    expRuns (Extract A q₂) ≤ (q₂ : ℝ≥0∞) + 9 := by
  obtain ⟨marginal, loss, runs⟩ := fourEntryJointRecoveryFirstAccepting base date pm digest pairing bp2
    messageHash keyGen key sign issuer point nondegenerate policy encodeNonce injectiveNonce
    checkedMap seedChecks deviceChecks A q₁ q₂ hq₁ hq₂ (profile := profile)
  refine ⟨marginal, ?_, runs⟩
  refine le_trans (prEvent_mono _ _ _ ?_) loss
  rintro z ⟨acc, miss⟩
  refine ⟨acc, ?_⟩
  rintro ⟨c, out, orig, ok⟩
  refine miss ⟨c, out, orig, ok, ?_⟩
  rw [← orig]
  exact certificateValid_sat base date pm digest pairing bp2 messageHash keyGen key sign issuer
    point nondegenerate policy encodeNonce _ _ _ c ok

end DeviceBinding.AcceptedTranscript.G9
