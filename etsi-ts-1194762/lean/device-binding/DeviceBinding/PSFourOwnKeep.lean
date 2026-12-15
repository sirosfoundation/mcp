-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnProjection

/-! # Keep both the verifier replies and the exact wallet cache in one trial -/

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

open Decoration
variable (dummy : (registered p).Packet)
    (wallet : OracleComp (ProverSpec (PSFour.Address GT 6 6 0) (Reply 4)) (Option (ReadPacket p)))
    (start : Cache (PSFour.Address GT 6 6 0) (Reply 4))
local notation "client" => totalWallet p n dummy wallet

def restore (z : Step p GT) : Option (ReadPacket p) × Cache H A :=
  (unmark p n (z.1.1,z.2.1),z.1.2)

/-- Four extra reads always take place. On success they are cached.
On abort the output is unmarked only after the actual reads. -/
theorem restore_joint
    (valid : ∀ z ∈ support ((simulateQ roImpl wallet).run start),
      ∀ o a, z.1 = some (o,a) → o.scalar.nonce.val = n.val ∧
        ∀ j, z.2 ((S).keys e o j) = some (a j)) :
    restore p n <$> checkpoint ((S).keys e) client start =ᵈ
      (simulateQ roImpl wallet).run start := by
  simp only [checkpoint,totalWallet,simulateQ_map,StateT.run_map,bind_map_left,
    map_bind,map_pure]
  conv_rhs => rw [← bind_pure (x := (simulateQ roImpl wallet).run start)]
  refine EvalDistEq.bind_congr_of_support ((simulateQ roImpl wallet).run start) fun z hz => ?_
  rcases z with ⟨_|⟨o,a⟩,c⟩
  · simp only [restore,fill,Option.map_none,Option.getD_none,abort_marker]
    exact EvalDistEq.bind_const _ _
  · obtain ⟨ok,hit⟩ := valid _ hz o a rfl
    simp only [restore,fill,Option.map_some,Option.getD_some,WordReader.collect_run_cached _ _ _ hit,
      pure_bind,proper_packet p n o a ok]
    exact EvalDistEq.rfl

end DeviceBinding.PSFour.Typed.Six
