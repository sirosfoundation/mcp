-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPhase
import DeviceBinding.PSFourOwnIssuer

/-! # Publicly verifiable successful calls in the actual signing experiment -/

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

variable (direct : Bool)
    (x : Prefix GT) (hx : x ∈ support (issue p e base (rawMessages d)))
local notation "client" => phase p d n e (Prod.fst (Prod.snd x)) direct

include hx

theorem issued_inputs :
    x.2.2.1 = (fun _ => none) ∧ x.2.2.2 = [rawMessages d] ∧ x.2.1.record = rawMessages d := by
  rw [draw_law] at hx
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hx
  obtain ⟨_,_,_,_,rfl⟩ := hx
  exact ⟨rfl,rfl,rfl⟩

/-- All four cached words really are present, including the native device
address, for each successful return. There is no assumption of success. -/
theorem phase_support
    (z : Option (ReadPacket p) × Cache H A)
    (hz : z ∈ support ((simulateQ roImpl client).run x.2.2.1))
    (o : (S).Packet) (a : Fin 4 → A) (ho : z.1 = some (o,a)) :
    (S).AcceptsPacket (profile := .sharedBit) e Subtype.val (x.1,x.2.2.2,n,o,a) ∧
    ∀ j, z.2 ((S).keys e o j) = some (a j) := by
  rw [(issued_inputs p d e base x hx).1] at hz
  have reached : some (o,a,z.2) ∈ support
      (collectFinal p <$> (simulateQ roImpl client).run (fun _ => none)) := by
    rw [support_map]
    exact ⟨z,hz,by simp [collectFinal,ho]⟩
  rw [phase_exact] at reached
  obtain ⟨v,hv,hpost⟩ := (mem_support_bind_iff _ _ _).mp reached
  have release : Released p d n v := by
    by_contra no
    rw [post_stop p d n e x.2.1 direct hv no] at hpost
    simp at hpost
  let f : PSDate.Holder 6 RawIssuerMessage → PluginNonce →
      OracleComp (ProverSpec H A) (S).Packet := fun _ _ => pure o
  have h := post_ok p d n e base f x hx direct hv release _ hpost
  obtain ⟨_,_,_,_,_,_,_,_,_,out,_,_,send,_,_,_,_,_,pass,found,_⟩ := h
  obtain rfl := Option.some.inj send
  exact ⟨pass,found⟩

end DeviceBinding.PSFour.Typed.Six
