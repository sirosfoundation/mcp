-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnRegistration
import DeviceBinding.PSFourWalletLive
import DeviceBinding.PSFourTypedDelivery

/-! # The real four-entry typed PS holder with its own device envelope

Fix each signing draw before sampling the nonce. On delivery of the
honest device slot, all four reads are correct on every total extension
of the native cache. There is one public PS request and no BBS envelope.
The priority of earlier reads is retained. -/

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

abbrev Prefix (GT : Type) := PS.Secret BLSScalar 6 × PSDate.Holder 6 RawIssuerMessage ×
  Cache (PSFour.Address GT 6 6 0) A × List (Fin 6 → RawIssuerMessage)

def Complete (x : Prefix GT) (t : (S).C.Tape) (last : Cache Key A) (K : P256Point)
    (raw : ByteArray) : Prop :=
  x.2.2.2 = [rawMessages d] ∧ x.2.2.1 = (fun _ => none) ∧ x.2.1.record = rawMessages d ∧
  ∃ (s : (S).codec.Stmt) (f : (S).codec.First) (z : DeviceResponses 4 cfg.reps),
    s.val = raw ∧ ((S).codec.nativeFirst s f).noncePoint = K ∧
    ∀ oracle : H → A, (∀ i v, last i = some v → oracle (.inr i) = v) →
      let q := (S).walletQueries e x.2.1 n t p.cyclic s f
      let a := oracle ∘ q
      let u := (S).walletPacket x.2.1 n t p.cyclic s f z a
      (S).AcceptsPacket e Subtype.val (x.1,x.2.2.2,n,u,a) ∧
      ∀ i, (S).keys e u i = q i

theorem complete_of_device (x : Prefix GT) (hx : x ∈ support runPrefix)
    (t : (S).C.Tape) (keep : (S).C.keep t.mask = true)
    (last : Cache Key A) (K : P256Point) (raw : ByteArray)
    (sent : Delivered (cfg := cfg) request domain
      (PS.commitments p.pg id (messages d) t.two.opening) p.pg p.digest n last K raw) :
    Complete p d n e x t last K raw := by
  obtain ⟨sk,w,σ,log⟩ := x
  obtain ⟨_,hl,hσ,_,_,_,hm,_,_⟩ :=
    HolderPorts.supportedStart S (rawMessages d) after e base (raw_admitted d) hx
  obtain ⟨s,f,z,b,hs,hn,hp,_,hk,cell,check⟩ := sent
  refine ⟨hl,hσ,hm,s,f,z,hs,hk,?_⟩
  intro oracle extendsCache
  let a := oracle ∘ (S).walletQueries e w n t p.cyclic s f
  have observed : a 3 = b := by
    exact extendsCache _ _ cell
  have tied : PS.commitments (S).C.pg (S).C.pos ((S).C.toConfig.fullVector w) t.two.opening =
      (DeviceCanonicalCodecs.Stmt.decoded (S).codec s).coreCommitments := by
    change PS.commitments p.pg id (policy.encode ∘ w.record) t.two.opening = _
    rw [hm,show policy.encode ∘ rawMessages d = messages d from raw_encode d]
    exact hp.symm
  have accepted := (S).issued_packet e w n t p.cyclic s f z a base (rawMessages d) after
    (ready p d) keep hx tied hn (by rw [observed]; exact check)
  exact accepted.2.2.2

end DeviceBinding.PSFour.Typed.Six
