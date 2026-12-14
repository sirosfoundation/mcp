-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FourWalletContext
import DeviceBinding.FourWalletIssuanceSigning
import DeviceBinding.G9FirstAcceptingRecovery

/-! # First-accepting recovery at the six-message wallet registration -/

namespace DeviceBinding.AcceptedTranscript.FourWallet

open OracleComp OracleSpec ENNReal Rewinding Star Socket CanonicalFourSlot G9 AnonymousEnrollment

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The nonce is sampled by the original G9 game, after issuance. -/
def recoveryNonce (i : Fin (2 ^ 256)) : ByteArray := bytes (frameUint 32 i.val)

private theorem read_recoveryNonce (i : Fin (2 ^ 256)) :
    unsigned (octets (recoveryNonce i)) = i.val := by
  simpa [recoveryNonce, bytes, octets] using unsigned_frameUint 32 i.val i.isLt

theorem recoveryNonce_injective : Function.Injective recoveryNonce := by
  intro i j eq
  apply Fin.ext
  rw [← read_recoveryNonce i, eq, read_recoveryNonce]

theorem recoveryNonce_size (i : Fin (2 ^ 256)) : (recoveryNonce i).size = 32 := by
  simp [recoveryNonce, bytes, ByteArray.size, frameUint_length]

private theorem unsignedBound (word : Octets) : unsigned word < 256 ^ word.length := by
  induction word using List.reverseRecOn with
  | nil => decide
  | append_singleton init b ih =>
    have hb := UInt8.toNat_lt b
    simp only [List.length_append, List.length_singleton, pow_succ, unsigned,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    change 256 * unsigned init + b.toNat < 256 ^ init.length * 256
    omega

/-- Every nonce of the wallet registration is an admissible nonce draw. -/
theorem recoveryNonce_covers (n : Nonce) : ∃ i, recoveryNonce i = n.val := by
  have length : (octets n.val).length = 32 := Array.length_toList.trans n.property
  have bound : unsigned (octets n.val) < 256 ^ 32 := by
    simpa only [length] using unsignedBound (octets n.val)
  refine ⟨⟨unsigned (octets n.val), bound⟩, ?_⟩
  change bytes (frameUint 32 (unsigned (octets n.val))) = n.val
  have eq := frameUint_unsigned (octets n.val)
  rw [length] at eq
  rw [eq, bytes_octets]

namespace Parameters

variable (p : Parameters) (n : Nonce) (exponent : (Fin 6 → BLSScalar) → BLSScalar)

local notation "B" => p.base policy.readDisclosed n
local notation "Setup" => BbsEphRequest.issuerSetup B p.bp₂

/-- The public key, secret and domain are precisely those of the wallet. -/
noncomputable def g9Key : ConfiguredBbsSigningKey Setup where
  scalar := p.x
  nonidentity := issuer_nonzero _ _ p.x_ne p.bp_ne
  domain := p.domain
  domainRead := p.domain_registered policy.readDisclosed n

local notation "Output" => RegisteredWireOutput B date p.pm p.digest
local notation "Answer" => MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc

abbrev RecoveryAdversary := UnfAdv Key Answer BLSScalar BlsG1 RawIssuerMessage
  (Fin (2 ^ 256)) Output (ConfiguredBbsPublicKey Setup) 6

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
variable (nondegenerate : ∀ a : BlsG1, pairing a p.bp₂ = 0 → a = 0)

local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)
local notation "R" => originalScalarReads B date p.pm p.digest
local notation "V" => registeredScalarPorts B pairing p.bp₂ O W date p.pm R
local notation "D" => runtimeDevicePort B O
local notation "Hash" => (deviceSignatureRepresentative ∘ p.digest)
local notation "Keys" => (pure () : ProbComp Unit)
local notation "KeyAt" => (fun _ : Unit => p.g9Key n)
local notation "Sign" => (fun (_ : Unit) m => checkedBbsSign p.gen p.domain p.x (exponent m) m)
local notation "Public" => ConfiguredBbsSigningKey.publicKey (p.g9Key n)
local notation "C" => runtimeBbsCorePort B pairing p.bp₂ O W Keys KeyAt Sign Public rfl nondegenerate
local notation "P" => registeredPlugins B pairing p.bp₂ O W date p.pm R
local notation "X" => socket (profile := Profile.sharedBit) (deviceCodec B) V D p256_order_annihilates
  Hash p.ped tomGT tomHT (fun _ => true) C P
local notation "SlotNonce" => registeredSlotNonce B pairing p.bp₂ O W date p.pm R
local notation "Disclosed" => runtimeRawDisclosed B O policy
local notation "Decorate" => decorateOriginalUnforgeAdv (keys (deviceCodec B) V D)
local notation "Extract" => fourEntryCertificateExtractorFirstAccepting (profile := Profile.sharedBit)
  B date p.pm p.digest pairing p.bp₂ Hash Keys KeyAt Sign Public rfl nondegenerate policy
local notation "Accepted" => realLayoutOriginalAccepted (profile := Profile.sharedBit)
  B date p.pm p.digest pairing p.bp₂ Hash Keys KeyAt Sign Public rfl nondegenerate recoveryNonce
local notation "Valid" => CertificateValid (profile := Profile.sharedBit)
  B date p.pm p.digest pairing p.bp₂ Hash Keys KeyAt Sign Public rfl nondegenerate policy recoveryNonce

/-- The same fixed-key signing instance as in `issue_credential`. The fitted
raw reader and both issuance checks are discharged for the registered layout.
The reduction term is retained, with no security claim for a fixed key. -/
theorem recoveryFirstAccepting (A : p.RecoveryAdversary n) (q₁ q₂ : Nat)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st nonce, IsQueryBoundP (A.phase2 st nonce) (· matches .inr _) q₂) :
    Pr{let z ← (Extract A q₂)}[Accepted z.1.issuerKey z.1.nonce z.1.original] =
      adv (fourSlotOriginalRawAcceptExp (deviceCodec B) V D p256_order_annihilates Hash
        p.ped tomGT tomHT (fun _ => true) C P policy recoveryNonce SlotNonce A) ∧
    Pr{let z ← (Extract A q₂)}[Accepted z.1.issuerKey z.1.nonce z.1.original ∧
      ¬ ∃ c, z.1.certificate = some c ∧ c.original = z.1.original ∧
        Valid z.1.issuerKey z.1.issuances z.1.nonce c] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card (Fin (2 ^ 256)) +
      ((q₂ + 8) * fourEll Profile.sharedBit 4 cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
      FirstAccepting.B_FA X policy.encode policy.admits (Decorate A) (q₂ + 4) (Disclosed ∘ Prod.fst) ∧
    expRuns (Extract A q₂) ≤ (q₂ : ℝ≥0∞) + 9 :=
  fourEntryJointRecoveryFirstAccepting (profile := Profile.sharedBit) B date p.pm p.digest pairing p.bp₂
    Hash Keys KeyAt Sign Public rfl nondegenerate policy recoveryNonce recoveryNonce_injective rfl
    (seedChecks B p.pm rfl rfl) (deviceChecks B rfl (fun _ => rfl) rfl) A q₁ q₂
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st nonce => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st nonce))

end Parameters
end DeviceBinding.AcceptedTranscript.FourWallet
