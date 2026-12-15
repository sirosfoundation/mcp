-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnAttempt
import DeviceBinding.PSFourOwnPublic

/-! # The optional PS wallet as a single oracle client on a fresh game cache -/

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

variable (w : PSDate.Holder 6 RawIssuerMessage) (direct : Bool)
noncomputable def phase :
    OracleComp (ProverSpec H A) (Option (ReadPacket p)) := do
  let t ← liftComp (tapes p direct) (ProverSpec H A)
  typedAttempt p d n e w t

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem phase_calls :
    IsQueryBoundP (phase p d n e w direct) (· matches .inr _) 36 := by
  unfold phase
  refine IsQueryBoundP.mono ?_ (Nat.zero_add 36).le
  refine isQueryBoundP_bind (n := 0) (m := 36) ?_ ?_
  · exact (isQueryBoundP_congr_pred fun i => by cases i <;> rfl).mp
      (isQueryBoundP_liftComp_zero («H» := H) (Chal := A) (tapes p direct))
  intro t _
  exact (isQueryBoundP_congr_pred fun i => by cases i <;> rfl).mp (attempt_calls p d n e w t)

theorem phase_exact :
    collectFinal p <$> (simulateQ roImpl (phase p d n e w direct)).run (fun _ => none) =
      run p d n direct >>= post p d n e w := by
  rw [phase,simulateQ_bind,StateT.run_bind,roImpl_liftComp,bind_map_left,map_bind,
    run,bind_assoc]
  exact bind_congr fun t => attempt_exact p d n e w t

/-- This second form uses the actual public continuation with the received
credential. Neither form filters away a failed device or transfer attempt. -/
theorem phase_public (h : w.record = rawMessages d) :
    collectFinal p <$> (simulateQ roImpl (phase p d n e w direct)).run (fun _ => none) =
      (do
        let z ← run p d n direct
        submit p n e w (z.map (dataOf p d n))) := by
  rw [phase_exact]
  exact bind_congr fun z => (submit_eq p d n e w h z).symm

end DeviceBinding.PSFour.Typed.Six
