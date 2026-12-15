-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnRead
import DeviceBinding.PSFourOwnDraw

/-! # Recover the exact supplied values on the support of the real sampler -/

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

theorem supported_draw (direct : Bool) {v : Draw p d n}
    (ho : some v ∈ support (run p d n direct)) :
    v.2 ∈ support (device p d n v.1.two.opening) := by
  unfold run at ho
  erw [mem_support_bind_iff] at ho
  obtain ⟨t,_,ho⟩ := ho
  unfold gated at ho
  split at ho
  · simp only [tryDevice,support_map, Set.mem_image] at ho
    obtain ⟨_,⟨z,hz,rfl⟩,h⟩ := ho
    cases Option.some.inj h
    exact hz
  · simp at ho

def Read (z : Attempt p d n r) : Prop :=
  let width := count (cfg := cfg) request domain pts p.pg 128 32 p.digest n
  ∃ U salt K tr body xs v, z.view = (U, some (salt,K,tr,body)) ∧ tr.selected = some xs ∧
    recoverView request domain C width z.view = some v ∧
    Supplied (cfg := cfg) request domain pts p.pg p.digest n (widen (cfg := cfg) width z.cache)
      K ((C).message U salt) v

theorem actual (direct : Bool) {o : Option (Draw p d n)}
    (ho : o ∈ support (run p d n direct)) (hr : Released p d n o) :
    ∃ v, o = some v ∧ (scalar p).keep v.1.mask = true ∧ Read p d n v.1.two.opening v.2 := by
  obtain ⟨⟨t,z⟩,rfl,keep,U,salt,K,tr,body,xs,h,hx,_⟩ := hr
  have hz := supported_draw p d n direct ho
  obtain ⟨v,hv,ok⟩ := supplied (cfg := cfg) request domain
    (PS.commitments p.pg id (messages d) t.two.opening) salt p.pg 128 32 p.digest n
    fits _ (admitsDevice p d n t.two.opening) (fun _ => none)
    (Or.inr (Or.inr rfl)) validTransfer rfl hz h hx
  exact ⟨⟨t,z⟩,rfl,keep,U,salt,K,tr,body,xs,v,h,hx,hv,ok⟩

end DeviceBinding.PSFour.Typed.Six
