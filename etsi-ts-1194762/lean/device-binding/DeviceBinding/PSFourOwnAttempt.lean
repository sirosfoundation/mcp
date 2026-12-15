-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnCall
import DeviceBinding.PSFourOwnTailCall

/-! # One bounded four-entry attempt in the challenger's cache -/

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

variable (w : PSDate.Holder 6 RawIssuerMessage)
    (t : (registered p).C.Tape)
local notation "atPoints" => PS.commitments p.pg id (messages d) t.two.opening
local notation "Program" => OracleComp (ProverSpec H A) (Option (ReadPacket p))

/-- The signer secret is confined to deviceCall. The subsequent
computation sees its view and continues on the challenger's current cache. -/
noncomputable def launch : Program := do
  let z ← deviceCall (GT := GT) p d n t.two.opening
  afterDevice p n e w t atPoints z.1

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem launch_calls :
    IsQueryBoundP (launch p d n e w t) (· matches .inr _) 36 := by
  refine isQueryBoundP_bind (n := 32) (m := 4) ?_ ?_
  · exact (isQueryBoundP_congr_pred fun i => by cases i <;> rfl).mp
      (deviceCalls (GT := GT) p d n t.two.opening)
  intro z _
  exact (isQueryBoundP_congr_pred fun i => by cases i <;> rfl).mp
    (after_calls p n e w t atPoints z.1)

theorem launch_exact :
    collectFinal p <$> (simulateQ roImpl (launch p d n e w t)).run (fun _ => none) =
      (do
        let z ← device p d n t.two.opening
        finishView p n e atPoints w t z) := by
  rw [launch,simulateQ_bind,StateT.run_bind,deviceCall_empty,bind_map_left,map_bind]
  exact bind_congr fun z => after_exact p n e w t atPoints z

/-- An early mask stop never queries the oracle. -/
noncomputable def typedAttempt : Program :=
  if (scalar p).keep t.mask then launch p d n e w t else pure none

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem attempt_calls :
    IsQueryBoundP (typedAttempt p d n e w t) (· matches .inr _) 36 := by
  unfold typedAttempt
  split
  · exact (isQueryBoundP_congr_pred fun i => by cases i <;> rfl).mp (launch_calls p d n e w t)
  · exact isQueryBoundP_pure _ _ _

theorem attempt_exact :
    collectFinal p <$> (simulateQ roImpl (typedAttempt p d n e w t)).run (fun _ => none) =
      gated p d n t >>= post p d n e w := by
  unfold typedAttempt gated
  split
  · rw [launch_exact]
    simp only [tryDevice,bind_map_left]
    rfl
  · simp [simulateQ_pure,StateT.run_pure,collectFinal,post]

end DeviceBinding.PSFour.Typed.Six
