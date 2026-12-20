-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmIssuerView

/-! # A public readback on every live trial, including a refused mask -/

namespace DeviceBinding.PSDatePm.Config
open PSDate (Holder)
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg GT Nonce : Type} (C : Config L N D k Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (M : Fin L → Msg) (pack : Nonce → PluginNonce)
    (digest : BindingDigest) (tape : C.Tape)

local notation "H" => Address GT L N D
local notation "Out" => Family.Decorated 2 (Packet L N D k Msg)
local notation "X" => C.pair e
local notation "J" => C.toConfig.signer e base

open AcceptedTranscript.G2
open PSDate.Config (fresh_step)
local notation "A" => C.issueAndPresent e cyclic M pack digest tape
variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
local notation "Transcript" => View GT L N D k Msg
local notation "Cache₃" => Table GT L N D

variable (ok : C.Ready M)
include ok
theorem full_view :
    C.observe e tape <$> (X).onlineOriginal J A =ᵈ
      (do
        let k ← (J).keyGen
        let v ← (J).draw k
        let n ← $ᵗ Nonce
        let w := C.toConfig.issuedHolder base M k v
        presentView w.key n <$>
          C.readPacket e w (pack n) digest cyclic (fun _ => none) tape) := by
  by_cases kept : C.keep tape.mask = true
  · exact C.fixed_issuer_view e base cyclic M pack digest tape ok kept
  unfold Pair.onlineOriginal
  rw [C.issuedStart e base cyclic M pack digest tape ok.admits]
  simp only [bind_assoc,pure_bind]
  erw [map_bind]
  refine EvalDistEq.bind_right _ fun sk => ?_
  erw [map_bind]
  refine EvalDistEq.bind_right _ fun v => ?_
  erw [map_bind]
  refine EvalDistEq.bind_right _ fun n => ?_
  simp only [readPacket,ite_eq_right kept,map_pure]
  have drop (q : ProbComp (Family.Decorated 2 (Packet L N D k Msg) × (Fin 3 → FieldWord))) :
      C.observe e tape <$> ((fun r => (sk,[M],n,r)) <$> q) =ᵈ
        (pure (presentView (PS.publicKey C.base sk) n
          ((none : Option Transcript), (fun _ => none))) : ProbComp (IssuedView GT L N D k Msg Nonce)) := by
    rw [Functor.map_map]
    simp only [observe,ite_eq_right kept,completeView]
    exact EvalDistEq.map_const _ _
  exact drop (game2 (C.setting e) (fun _ => none)
    ((A).phase2 (C.toConfig.issuedHolder base M sk v) n))

noncomputable def playIssued (t : ProbComp C.Tape) :
    ProbComp (IssuedView GT L N D k Msg Nonce) := do
  let a ← t
  C.observe e a <$> (X).onlineOriginal J (C.issueAndPresent e cyclic M pack digest a)

theorem issued_observation (t : ProbComp C.Tape) :
    C.playIssued e base cyclic M pack digest t =ᵈ
      (do
        let k ← (J).keyGen
        let v ← (J).draw k
        let n ← $ᵗ Nonce
        let w := C.toConfig.issuedHolder base M k v
        presentView w.key n <$>
          (t >>= C.readPacket e w (pack n) digest cyclic (fun _ => none))) := by
  unfold playIssued
  refine (EvalDistEq.bind_right t
    (fun a => C.full_view e base cyclic M pack digest a ok)).trans ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun sk => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun v => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun n => ?_
  rw [map_bind]

end DeviceBinding.PSDatePm.Config
