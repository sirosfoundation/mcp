-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9CertificateSatisfaction
import Socket.Credential.BbsPublic

/-! # Successful issuance and public verification of the recovered credential -/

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



omit [Fintype Nonce] in
theorem extraction_issued (A : Adv) (q₁ q₂ : ℕ)
    (bound : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    {z : Observation × ℕ} (reached : z ∈ support (Extract A q₂)) :
    z.1.issuerKey ∈ support keyGen ∧
    ∀ M ∈ z.1.issuances, ∃ sig, policy.issue Model z.1.issuerKey M = some sig := by
  rw [fourEntryCertificateExtractorFirstAccepting,support_map] at reached
  obtain ⟨w,reach,rfl⟩ := reached
  simp only [realLayoutRecoveryFirstAccepting,mem_support_bind_iff,support_map] at reach
  obtain ⟨a,ha,⟨st,σ,log⟩,priorRun,n,_,r,_,rfl⟩ := reach
  have inv := phase1_inv (gameIssue (I := Model) policy.encode policy.admits a)
    (A.phase1 ((Model).pk a)) q₁
    ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (bound _))
    (fun _ => none) [] [] (by simp) _ priorRun
  refine ⟨ha,fun M hm => ?_⟩
  apply Option.isSome_iff_exists.mp
  exact (inv.2 M hm).resolve_left (by simp)

omit [Fintype Nonce] [SampleableType Nonce] in
theorem certificate_publicBbs (a : K) (log : List (Fin L → RawIssuerMessage)) (n : Nonce)
    (c : Payload) (valid : Valid a log n c) :
    c.record ∈ log ∧ policy.admits c.record ∧
    c.bbs.2.1 = (fun i => policy.encode (c.record i)) ∧
    Credential.Bbs.publicEquation pairing bp2 base.generators (key a).publicKey.point
      (key a).domain c.bbs.2.1 c.bbs.2.2 ∧
    Sat X policy.encode (Disclosed ∘ Prod.fst) c.record c.original := by
  obtain ⟨mem,adm,sat⟩ := certificateValid_sat base date pm digest pairing bp2 messageHash
    keyGen key sign issuer point nondegenerate policy encodeNonce a log n c valid
  obtain ⟨_,_,_,_,_,_,vec,_,sigEq,_⟩ := valid
  exact ⟨mem,adm,vec,Credential.Bbs.publicEquation_of_sigEq pairing bp2
    (x := (key a).scalar) rfl sigEq,sat⟩

end DeviceBinding.AcceptedTranscript.G9
