-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnMarginal
import DeviceBinding.PSFourOwnExact

/-! # A stopped native output cannot produce a partial verifier packet -/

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

theorem read_aborted (z : Attempt p d n r) (ha : aborts z.view) :
    recoverView request domain C (count (cfg := cfg) request domain pts p.pg 128 32 p.digest n)
      z.view = none := by
  unfold recoverView
  unfold aborts at ha
  cases h : z.view.2 with
  | none => simp
  | some a =>
    rcases a with ⟨salt,K,tr,body⟩
    rw [h] at ha
    change tr.selected = none at ha
    cases hf : tr.entered.getLast? <;>
      simp only [frameDeviceView,h,hf,ha,Option.bind_eq_bind,Option.bind_none,Option.bind_some]

theorem post_stop (w : PSDate.Holder 6 RawIssuerMessage)
    (direct : Bool) {o : Option (Draw p d n)} (ho : o ∈ support (run p d n direct))
    (no : ¬ Released p d n o) :
    post p d n e w o = pure none := by
  rcases o with _|⟨t,z⟩
  · rfl
  · have hz := supported_draw p d n direct ho
    have keep : (scalar p).keep t.mask = true := by
      unfold run at ho
      erw [mem_support_bind_iff] at ho
      obtain ⟨t',_,ho⟩ := ho
      unfold gated at ho
      split at ho
      · rename_i h
        simp only [tryDevice,support_map,Set.mem_image] at ho
        obtain ⟨_,⟨z',_,rfl⟩,eq⟩ := ho
        exact (congrArg (fun v : Draw p d n => (scalar p).keep v.1.mask)
          (Option.some.inj eq)).symm.trans h
      · simp at ho
    have ha : aborts z.view := by
      by_contra pass
      exact no ⟨⟨t,z⟩,rfl,keep,(sent_iff p d n t.two.opening (fun _ => none) hz).mpr pass⟩
    simp only [post,finishView,read_aborted p d n t.two.opening z ha]

end DeviceBinding.PSFour.Typed.Six
