-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnHistory
import DeviceBinding.PSFourOwnComparison

/-! # One fee for the two actual typed issuance experiments with different signed devices -/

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

local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "C₃" => scalar p
local notation "Oracle₃" => PSDatePm.Address GT 6 6 0
local notation "Cache₃" => PSDatePm.Config.Table GT 6 6 0
local notation "View₃" => PSDatePm.Config.View GT 6 6 0 1 RawIssuerMessage
open PSDatePm.BoundSession

open Socket.Credential.Session
variable [DecidableEq (PSDatePm.Address GT 6 6 0)] {State : Type}
local notation "Rounds" => List (Round State (PSDatePm.Address GT 6 6 0) FieldWord PluginNonce (Option (PSDatePm.Config.View GT 6 6 0 1 RawIssuerMessage)))

open MeasureTheory
local notation "Pk" => PS.Public BlsG2 6
local notation "Log" => History State Cache₃ PluginNonce (Option View₃)
variable (rs : List (Round State (PSDatePm.Address GT 6 6 0) FieldWord PluginNonce
     (Option (PSDatePm.Config.View GT 6 6 0 1 RawIssuerMessage))))
    (init : PS.Public BlsG2 6 → State)
    (start : PS.Public BlsG2 6 → PSDatePm.Config.Table GT 6 6 0)

private theorem common_draw {I O : Type} (μ : ProbComp I) (f g : I → ProbComp O)
    {cost : ℝ≥0∞} (h : ∀ i, tv (f i) (g i) ≤ cost) :
    tv (μ >>= f) (μ >>= g) ≤ cost := by
  refine (weighted μ μ f g (fun _ => cost) (fun i _ => h i)).trans ?_
  rw [same,zero_add]
  exact average_le _ _ fun _ _ => le_rfl

/-- Both sides run the actual first-phase program, with different
enrollment records permitted. The public data are the same in law.
There is one prior-cell charge, with no triangle factor. -/
theorem issuedComparison (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (d' : {s : P256Scalar // s ≠ 0}) (m q : ℕ) (ht : ∀ pk, CacheSize (start pk) m)
    (cap : ∀ a ∈ rs, a.queries ≤ q) :
    tv (issuedHistory p d e base rs init start) (issuedHistory p d' e base rs init start) ≤
      allowance rs.length m q := by
  unfold issuedHistory
  rw [draw_law,draw_law]
  simp only [bind_assoc,pure_bind]
  refine common_draw _ _ _ fun sk => ?_
  refine common_draw _ _ _ fun v => ?_
  let pk := PS.publicKey p.base sk
  exact (Independent.distance_map (Prod.mk pk) _ _).trans
    (scalarAdaptiveTwo p d e base gen d' sk v v rs (init pk) (start pk) m q (ht pk) cap)

end DeviceBinding.PSFour.Typed.Six
