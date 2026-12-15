-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPublicCache
import DeviceBinding.PSFourOwnIssuer

/-! # Public experiment retaining the wallet cache even on an aborted presentation -/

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

variable (nonce : ProbComp PluginNonce) (direct : Bool)
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "C₃" => scalar p
abbrev Retained (p : Provision) (GT : Type) :=
  PS.Public BlsG2 6 × PluginNonce × (Option (ReadPacket p) × Cache (PSFour.Address GT 6 6 0) (Reply 4))

/-- The issuer public key, verifier nonce, optional packet with all
replies and exact wallet cache. This forgets the private inputs and log. -/
def reveal (z : Export p × Cache H A) : Retained p GT :=
  (PS.publicKey p.base z.1.1,z.1.2.2.1,z.1.2.2.2,z.2)

noncomputable def retainedRun : ProbComp (Retained p GT) :=
  reveal p <$> withCache p d e base direct nonce

def omitStopped (o : Retained p GT) : Visible p GT :=
  (o.1,o.2.1,o.2.2.1.map (fun v => (v.1,o.2.2.2)))

theorem retained_expose :
    omitStopped p <$> retainedRun p d e base nonce direct =
      expose p d <$> live p d e base nonce direct := by
  rw [retainedRun,Functor.map_map,← cache_visible]
  rfl

theorem retained_law :
    retainedRun p d e base nonce direct = (do
      let k ← (J).keyGen
      let v ← (J).draw k
      let i ← nonce
      let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
      let z ← (simulateQ roImpl (phase p d i e w direct)).run (fun _ => none)
      pure (PS.publicKey p.base k,i,z)) := by
  unfold retainedRun withCache
  rw [draw_law]
  simp only [bind_assoc,pure_bind,map_eq_bind_pure_comp]
  rfl

theorem retained_snapshot (dummy : (registered p).Packet)
    {Ns : Type} (embed : Ns → PluginNonce) [SampleableType Ns] :
    reveal p <$> withSnapshot p d e base dummy direct embed =ᵈ
      retainedRun p d e base (embed <$> ($ᵗ Ns)) direct :=
  (snapshot_law p d e base dummy direct embed).map (reveal p)

end DeviceBinding.PSFour.Typed.Six
