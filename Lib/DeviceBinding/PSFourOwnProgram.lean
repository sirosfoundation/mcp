-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnDispatch
import DeviceBinding.PSFourOwnSupported

/-! # The complete live wallet, including its pre-nonce issuance and original device output -/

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

theorem post_ok (x : Prefix GT) (hx : x ∈ support runPrefix)
    (direct : Bool) {o : Option (Draw p d n)}
    (ho : o ∈ support (run p d n direct)) (hr : Released p d n o)
    (packet : Option (Final p GT)) (h : packet ∈ support (post p d n e x.2.1 o)) :
    Good p d n e x o packet := by
  obtain ⟨⟨t,z⟩,rfl,keep,U,salt,K,tr,body,xs,v,hz,hx',read,ok⟩ :=
    actual p d n direct ho hr
  simp only [post,finishView,read,support_map,Set.mem_image] at h
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨⟨t,z⟩,rfl,keep,U,salt,K,tr,body,xs,u,hz,hx',rfl,
    finish_supplied p d n e base after x hx t keep _ K _ v ok u hu⟩

variable (nonce : ProbComp PluginNonce) (direct : Bool)

abbrev Transcript (p : Provision) (d : {s : P256Scalar // s ≠ 0}) (GT : Type) :=
  Test p d GT × Option (Final p GT)

noncomputable def completeRun : ProbComp (Transcript p d GT) :=
  test p d e base after nonce direct >>= fun orig =>
  (fun packet => (orig,packet)) <$> post p d orig.2.1 e orig.1.2.1 orig.2.2

def Successful (u : Transcript p d GT) : Prop :=
  Good p d u.1.2.1 e u.1.1 u.1.2.2 u.2

end DeviceBinding.PSFour.Typed.Six
