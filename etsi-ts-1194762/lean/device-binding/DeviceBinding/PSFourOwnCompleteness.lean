-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnMarginal
import DeviceBinding.PSFourOwnExact
import DeviceBinding.PSFourOwnSalt

/-! # Unconditional completeness on a signed PS record with the actual native output -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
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

variable (nonce : ProbComp PluginNonce) (direct : Bool)
local notation "trial" => completeRun p d e base after nonce direct
local notation "pre" => test p d e base after nonce direct

def Unreleased (x : Test p d GT) : Prop := ¬ Released p d x.2.1 x.2.2

theorem failure_eq :
    Pr{let u ← trial}[¬ Successful p d e u] =
      Pr{let x ← pre}[Unreleased p d x] := by
  rw [← (original_law p d e base after nonce direct).prEvent_eq,prEvent_map]
  apply prEvent_congr_of_support
  intro u hu
  obtain ⟨hx,_,ho,hp⟩ := reached p d e base after nonce direct hu
  exact not_congr (post_iff p d u.1.2.1 e base after u.1.1 hx direct ho u.2 hp)

/-- Both mask policies include all stops and issuer outcomes. The
original device nonce point and all four reads are retained. -/
theorem liveCompleteness (salt : ∀ i ∈ support nonce, SaltBound p i) :
    Pr{let u ← trial}[¬ Successful p d e u] ≤
      maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  rw [failure_eq]
  unfold test
  apply Socket.prEvent_bind_le_of_support
  intro x _
  apply Socket.prEvent_bind_le_of_support
  intro i hi
  erw [prEvent_map]
  exact missing_le p d i direct (salt i hi)

theorem publicSaltCompleteness (small : FourWalletRetry.SmallSaltFibres p.digest) :
    Pr{let u ← trial}[¬ Successful p d e u] ≤
      maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ :=
  liveCompleteness p d e base after nonce direct fun i _ => salt_of_small p small i

end DeviceBinding.PSFour.Typed.Six
