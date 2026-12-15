-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnLimitedTerms
import DeviceBinding.PSFourOwnIssuerLimits
import DeviceBinding.PSFourOwnIssuedCap

/-! # Operationally capped PS recovery with all remaining terms and one public issuer call -/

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

local notation "embed" => issuedNonce
local notation "adv" => (fun d filler direct => registeredClient p d e filler direct embed)
local notation "ad" => (fun d filler direct => Decoration.client (Setup.keys S e) (adv d filler direct))
local notation "X" => Setup.pair (profile := Profile.sharedBit) S e
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base

local notation "encN" => (fun i => Subtype.val (embed i))


/-- All honest failures and extraction costs are charged. The four
remaining terms are PS authentication, Pedersen consistency, DATE and
device binding. The PS reduction only forwards the initial request. -/
theorem issuedBounded (small : FourWalletRetry.SmallSaltFibres p.digest) :
    ∃ filler : (registered p).Packet, ∀ (device : {s : P256Scalar // s ≠ 0}) (useDirect : Bool) (cut : ℕ),
    ((fun z => observeGame p embed ((S).forget z.1.1)) <$> (X).onlineCapped J (ad device filler useDirect) 40 cut =ᵈ
      savedPacket p device <$> live p device e base
        (issuedNonce <$> ($ᵗ Fin (2^256) : ProbComp _)) useDirect) ∧
    Pr{let z ← (X).onlineCapped J (ad device filler useDirect) 40 cut}[
      ¬ (accepted p e (observeGame p embed ((S).forget z.1.1)) ∧ (S).Recovered e encN z.1 ∧
        ForIssued p device e z.1)] ≤
      (2 ^ 122 : ℝ≥0∞)⁻¹ +
        (limitedTerms p device e base filler useDirect (cut+1) + 45 / ((cut+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ z ∈ support ((X).onlineCapped J (ad device filler useDirect) 40 cut), z.2 ≤ cut+1) ∧
    ∀ pk, IsQueryBoundP ((X).limitedMap (ad device filler useDirect) 40 (cut+1) (X).authOut pk)
      (fun u => u.isRight = true) 1 := by
  obtain ⟨filler,all⟩ := issuedCapped p e base small
  refine ⟨filler,?_⟩
  intro device useDirect cut
  obtain ⟨eq,b,c⟩ := all device useDirect cut
  erw [limitedTerms_eq p device e base filler useDirect (cut+1)] at b
  exact ⟨eq,b,c,fun pk => (issuer_budget p device e filler useDirect issuedNonce pk (cut+1)).2.2.1⟩

end DeviceBinding.PSFour.Typed.Six
