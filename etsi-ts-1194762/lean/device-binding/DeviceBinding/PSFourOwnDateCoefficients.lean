-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnLiveTerms

/-! # The actual DATE break gives a relation on the common public generators -/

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

local notation "X" => Setup.pair (profile := Profile.sharedBit) S e
/-- The extra guard on the first coordinate is the DATE break predicate. -/
def dateCoefficients : Option (DateRangePortStatement × (BLSScalar × BLSScalar)) → List BLSScalar
  | none => []
  | some (_,a,b) => if a = 0 then [] else [a,b]

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem date_report (r : Option ((X).frame.Statement 0 × ((X).frame.meaning 0).Brk)) :
    IsGenRel [p.pg.Y0,p.pg.Y1] (dateCoefficients r) ↔
      ∃ s b, r = some (s,b) ∧ ((X).frame.meaning 0).breaks s b := by
  suffices h : ∀ z : Option (DateRangePortStatement × (BLSScalar × BLSScalar)),
      IsGenRel [p.pg.Y0,p.pg.Y1] (dateCoefficients z) ↔
      ∃ (s : DateRangePortStatement) (b : BLSScalar × BLSScalar),
        z = some (s,b) ∧ b.1 ≠ 0 ∧ b.1 • p.pg.Y0 + b.2 • p.pg.Y1 = 0 from h r
  rintro (_|⟨s,a,b⟩)
  · simp [IsGenRel, dateCoefficients]
  constructor
  · intro h
    by_cases ha : a = 0
    · simp [IsGenRel,dateCoefficients,ha] at h
    exact ⟨s,(a,b),rfl,ha,by simpa [IsGenRel,dateCoefficients,ha] using h⟩
  · rintro ⟨s',⟨x,y⟩,eq,ha,h⟩
    cases eq
    change a ≠ 0 at ha
    simpa [IsGenRel,dateCoefficients,ha] using h

end DeviceBinding.PSFour.Typed.Six
