-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnBothFrames
import DeviceBinding.PSFourOwnUniformNonce

/-! # Average the registered BBS wallet over the same challenge space -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 540000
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
variable (b : Parameters) (ex : (Fin 6 → BLSScalar) → BLSScalar)

def registeredNonce (j : Fin (2^256)) : Nonce :=
  ⟨recoveryNonce j,recoveryNonce_size j⟩

noncomputable def registeredCheck [DecidableEq GT] (m : Nonce) : ProbComp Bool :=
  let wt := credential d b.gen b.domain b.x (ex (messages d))
  (b.publicData policy.readDisclosed m).wallet wt >>=
    verifyWalletObservation (b.context policy.readDisclosed m) b.bp₂ b.digest e

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem bbsUniform [DecidableEq GT]
    (sign : b.Signable d (ex (messages d)))
    (salt : ∀ m : Nonce,
      FourWalletRetry.FrameSaltFibres (b.context policy.readDisclosed m) b.digest) :
    Pr{let v ← ($ᵗ Fin (2^256) : ProbComp _) >>= fun j =>
      registeredCheck d e b ex (registeredNonce j)}[v = false] ≤ (2 ^ 123 : ℝ≥0∞)⁻¹ := by
  apply prEvent_bind_le_of_forall_le
  intro j
  obtain ⟨_,_,_,budget,_⟩ := b.issuedWalletOnFrames (registeredNonce j) d ex e sign (salt _)
  exact budget

end DeviceBinding.PSFour.Typed.Six
