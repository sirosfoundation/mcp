-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnOutcome
import DeviceBinding.PSFourOwnPositive
import DeviceBinding.PSFourOwnLive

/-! # Unfiltered four-entry completeness for the native PS-specific issuer client -/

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
local notation "actualRun" => live p d e base nonce direct

/-- The issued holder, original log, nonce, device draw and partial cache
are unfiltered. The complete verifier run has no further failure branch.
Both mask policies include all stops without conditioning. -/
theorem liveFour (salt : ∀ i ∈ support nonce, SaltBound p i) :
    (Prod.fst <$> actualRun =ᵈ staged p d e base nonce direct) ∧
    (∀ u ∈ support actualRun, Successful p d e u ↔ u.2 ≠ none) ∧
    Pr{let u ← actualRun}[u.2 = none] =
      Pr{let x ← staged p d e base nonce direct}[Unreleased p d x] ∧
    Pr{let u ← actualRun}[¬ Successful p d e u] ≤
      maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  obtain ⟨i,hi⟩ := support_nonempty nonce
  obtain ⟨f⟩ := continuation_exists (GT := GT) p d i (salt i hi)
  rw [live_eq p d e base f]
  have eq : staged p d e base nonce direct = test p d e base f nonce direct := rfl
  rw [eq]
  refine ⟨original_law p d e base f nonce direct,fun _ => supported_packet p d e base f nonce direct,?_,
    liveCompleteness p d e base f nonce direct salt⟩
  rw [← failure_eq p d e base f nonce direct]
  apply prEvent_congr_of_support
  intro u hu
  rw [supported_packet p d e base f nonce direct hu,not_not]

theorem liveExists (salt : ∀ i ∈ support nonce, SaltBound p i) :
    ∃ u ∈ support actualRun, Successful p d e u := by
  by_contra! h
  have one : Pr{let u ← actualRun}[¬ Successful p d e u] = 1 :=
    prEvent_eq_one_of_forall_mem_support _ _ h
  have hle := (liveFour p d e base nonce direct salt).2.2.2
  rw [one] at hle
  exact (loss_small direct).not_ge hle

end DeviceBinding.PSFour.Typed.Six
