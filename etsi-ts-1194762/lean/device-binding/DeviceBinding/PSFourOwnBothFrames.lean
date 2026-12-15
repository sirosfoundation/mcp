-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnBoth

/-! # Check the two honest wallets with separate local hypotheses at their actual frames -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d) r d

open Star
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
local notation "A" => MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc
local notation "H" => PSFour.Address GT 6 6 0
local notation "S" => registered p
variable (after : PSDate.Holder 6 RawIssuerMessage → PluginNonce →
    OracleComp (ProverSpec (PSFour.Address GT 6 6 0)
      (MixedChallenge .sharedBit 4 cfg.reps cfg.bc)) (Setup.Packet (registered p)))
local notation "runPrefix" => HolderPorts.issuancePrefix S (rawMessages d) after e base

open AnonymousEnrollment G9 G2 G1
variable (b : Parameters) (m : Nonce) (ex : (Fin 6 → BLSScalar) → BLSScalar)
local notation "ps" => fromBbs b
local notation "bs" => b.publicData policy.readDisclosed m
local notation "wt" => credential d b.gen b.domain b.x (ex (messages d))

/-- The contexts differ. Each gets its own frame salt premise, even
though the digest, nonce, device and signed values are shared. -/
theorem bothOnFrames [DecidableEq GT]
    (sign : b.Signable d (ex (messages d)))
    (bbsSalt : FourWalletRetry.FrameSaltFibres (b.context policy.readDisclosed m) b.digest)
    (psSalt : SaltBound ps (sameNonce m)) :
    let check := (bs).wallet wt >>=
      verifyWalletObservation (b.context policy.readDisclosed m) b.bp₂ b.digest e
    policy.issue (configuredCoreIssuer _ (b.signingKey m) ex) () (rawMessages d) =
      some ((wt).signaturePoint,(wt).signatureExponent) ∧ (bs).admitted wt b.x ∧
    (0 < Pr{let v ← check}[v = true]) ∧
    (Pr{let v ← check}[v = false] ≤ (2 ^ 123 : ℝ≥0∞)⁻¹) ∧
    ∀ direct : Bool,
      let out := expose ps d <$> live ps d e base (pure (sameNonce m)) direct
      (∃ v ∈ support out, Verifies ps e v) ∧
      Pr{let v ← out}[¬Verifies ps e v] < (2 ^ 126 : ℝ≥0∞)⁻¹ := by
  obtain ⟨issued,admitted,positive,budget,_⟩ :=
    b.issuedWalletOnFrames m d ex e sign bbsSalt
  refine ⟨issued,admitted,positive,budget,fun direct => ?_⟩
  apply publicAvailability
  intro i hi
  rw [support_pure,Set.mem_singleton_iff] at hi
  subst i
  exact psSalt

end DeviceBinding.PSFour.Typed.Six
