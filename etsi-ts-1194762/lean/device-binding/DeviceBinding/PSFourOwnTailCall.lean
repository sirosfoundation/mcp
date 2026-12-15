-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnDispatch

/-! # The remaining wallet reads use the same challenger table -/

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

abbrev ReadPacket (p : Provision) := (registered p).Packet × (Fin 4 → Reply 4)

def collectFinal (x : Option (ReadPacket p) × Cache H A) : Option (Final p GT) :=
  x.1.map (fun v => (v.1,v.2,x.2))

variable (w : PSDate.Holder 6 RawIssuerMessage)
    (t : (registered p).C.Tape)
    (points : Fin 6 → BlsG1)
local notation "localC" => localDevice (cfg := cfg) request domain points p.pg 128 32 p.digest n
local notation "width" => count (cfg := cfg) request domain points p.pg 128 32 p.digest n

noncomputable def lastFour (v : LocalReturn request domain cfg) :
    OracleComp (ProverSpec H A) (ReadPacket p) := do
  let a ← WordReader.collect ((S).walletQueries e w n t p.cyclic v.msg v.head)
  pure ((S).walletPacket w n t p.cyclic v.msg v.head v.responses a,a)

noncomputable def afterDevice
    (u : SharedBitLocalPrivacy.View BlsG1 TomPoint (localC).stmt.commitments.length) :
    OracleComp (ProverSpec H A) (Option (ReadPacket p)) :=
  match recoverView request domain localC width u with
  | none => pure none
  | some v => some <$> lastFour p n e w t v

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem after_calls (u : SharedBitLocalPrivacy.View BlsG1 TomPoint (localC).stmt.commitments.length) :
    IsQueryBoundP (afterDevice p n e w t points u) (· matches .inr _) 4 := by
  unfold afterDevice
  split
  · exact isQueryBoundP_pure _ _ _
  · rw [isQueryBoundP_map_iff]
    unfold lastFour
    refine isQueryBoundP_bind (n := 4) (m := 0) ?_ (fun _ _ => isQueryBoundP_pure _ _ _)
    exact (isQueryBoundP_congr_pred fun i => by cases i <;> rfl).mp (WordReader.calls _)

theorem after_exact
    (u : Output BlsG1 TomPoint Key cfg (localC).stmt.commitments.length
      (Reply (localC).stmt.commitments.length)) :
    collectFinal p <$> (simulateQ roImpl (afterDevice p n e w t points u.view)).run
      (carry (widen (cfg := cfg) width u.cache)) = finishView p n e points w t u := by
  unfold afterDevice finishView
  cases recoverView request domain localC width u.view with
  | none => simp [simulateQ_pure,StateT.run_pure,collectFinal]
  | some v =>
    simp only [lastFour,simulateQ_bind,StateT.run_bind,
      simulateQ_pure,StateT.run_pure,finish,map_bind,map_pure]
    rfl

end DeviceBinding.PSFour.Typed.Six
