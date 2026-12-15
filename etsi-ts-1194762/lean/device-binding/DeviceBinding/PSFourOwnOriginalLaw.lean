-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnOriginalEvent
import DeviceBinding.PSFourOwnIssuedCache
import DeviceBinding.PSFourOwnTotal

/-! # The genuine PS issuer, nonce, honest attempt and four replies as a projection of the raw game -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 750000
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

variable (dummy : (registered p).Packet) (direct : Bool)
    {Ns : Type} (embed : Ns → PluginNonce) [SampleableType Ns]
local notation "adv" => registeredClient p d e dummy direct embed
local notation "ad" => Decoration.client (Setup.keys S e) adv
local notation "X" => Setup.pair (profile := Profile.sharedBit) S e
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "raw" => Decoration.play X J (Setup.keys S e) adv
local notation "encN" => (fun i => Subtype.val (embed i))

theorem unpack_raw :
    raw = (do
      let x ← issue p e base (rawMessages d)
      let i ← $ᵗ Ns
      (fun z => (x.1,x.2.2.2,i,z)) <$>
        Decoration.original ((S).keys e) x.2.2.1 ((adv).phase2 x.2.1 i)) := by
  simp only [Decoration.play,issue,bind_assoc,pure_bind]
  rfl

theorem honest_law :
    observeGame p embed <$> raw =ᵈ
      savedPacket p d <$> live p d e base (embed <$> ($ᵗ Ns)) direct := by
  rw [invoked_law,unpack_raw]
  unfold invoked
  erw [map_bind]
  refine EvalDistEq.bind_congr_of_support (issue p e base (rawMessages d)) fun x hx => ?_
  erw [map_bind,bind_map_left]
  refine EvalDistEq.bind_right ($ᵗ Ns) fun i => ?_
  erw [Functor.map_map]
  let keep := fun z : Option (ReadPacket p) => (x.1,x.2.2.2,embed i,z)
  have law := EvalDistEq.map (issued_answers p d (embed i) e base dummy direct x hx) keep
  simp only [Functor.map_map] at law
  simp only [map_eq_bind_pure_comp,Function.comp_def] at law ⊢
  exact law

end DeviceBinding.PSFour.Typed.Six
