-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnDistance

/-! # One bound for two release decisions followed by the same continuation -/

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

open Socket.Credential.Session MeasureTheory

private theorem contained (x y : ProbComp Bool) (ε : ℝ≥0∞)
    (hx : Pr{let z ← x}[z = false] ≤ ε) (hy : Pr{let z ← y}[z = false] ≤ ε)
    (event : Bool → Prop) :
    Pr{let z ← x}[event z] ≤ Pr{let z ← y}[event z] + ε := by
  by_cases hit : event true
  · have c : Pr{let z ← y}[¬event z] ≤ ε :=
      (prEvent_mono y _ _ (by rintro (_|_) h; exact rfl; exact (h hit).elim)).trans hy
    rw [prEvent_not_eq_one_sub] at c
    exact (prEvent_le_one _).trans (by rw [add_comm]; exact tsub_le_iff_right.mp c)
  · exact le_add_left ((prEvent_mono x _ _ (by
      rintro (_|_) h; exact rfl; exact (hit h).elim)).trans hx)

/-- Both draws fail with probability at most ε. Only their two
Boolean outcomes are visible. An arbitrary common continuation may
subsequently read the bit. The bound pays ε once. -/
theorem decision_tv {Y : Type} (x y : ProbComp Bool) (ε : ℝ≥0∞)
    (hx : Pr{let z ← x}[z = false] ≤ ε) (hy : Pr{let z ← y}[z = false] ≤ ε)
    (act : Bool → ProbComp Y) :
    tv (x >>= act) (y >>= act) ≤ ε := by
  refine (postprocess x y act).trans ?_
  let : MeasurableSpace Bool := ⊤
  refine iSup_le fun event => ?_
  change ENNReal.absDiff (𝒟[x] event.1) (𝒟[y] event.1) ≤ ε
  have E (z : ProbComp Bool) : 𝒟[z] event.1 = Pr{let b ← z}[b ∈ event.1] := by
    rw [prEvent_eq_evalDist_of_discrete,Set.ofPred_mem_eq]
  rw [E,E]
  exact ENNReal.absDiff_le_iff.mpr ⟨contained x y ε hx hy _,contained y x ε hy hx _⟩

end DeviceBinding.PSFour.Typed.Six
