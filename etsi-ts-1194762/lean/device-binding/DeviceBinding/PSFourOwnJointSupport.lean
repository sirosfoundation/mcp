-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnCommonBytes
import DeviceBinding.PSFourOwnJointCheck

/-! # Nonvacuous honest checks under the same retained bytes -/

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
variable (b : Parameters) (ex : (Fin 6 → BLSScalar) → BLSScalar) (direct : Bool)
    [DecidableEq GT]
local notation "coins" => (issuedNonce <$> ($ᵗ Fin (2^256) : ProbComp _))
local notation "ps" => fromBbs b
local notation "view" => expose ps d <$> live ps d e base coins direct
local notation "bs" => registeredCheck d e b ex
local notation "avg" => (($ᵗ Fin (2^256) : ProbComp _) >>= fun j => bs (registeredNonce j))

local notation "both" => compareWallets d e base b ex direct
theorem compare_supported
    (sign : b.Signable d (ex (messages d)))
    (salt : ∀ m : Nonce,
      FourWalletRetry.FrameSaltFibres (b.context policy.readDisclosed m) b.digest)
    (psSalt : ∀ i ∈ support coins, SaltBound ps i) :
    ∃ v ∈ support view, ∃ m : Nonce, bytes v.2.1.val = m.val ∧
      Verifies ps e v ∧ true ∈ support (bs m) := by
  obtain ⟨z,hz,hps,hb⟩ := shared_nonce_exists d e base b ex direct sign salt psSalt
  obtain ⟨eq,h⟩ := compare_same_bytes d e base b ex direct z hz
  refine ⟨z.1,?_,asRegistered z.1.2.1,eq.symm,hps,hb ▸ h⟩
  rw [← support_eq_of_evalDistEq (compare_ps d e base b ex direct),support_map]
  exact ⟨z,hz,rfl⟩

end DeviceBinding.PSFour.Typed.Six
