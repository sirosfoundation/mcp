-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmPrior

/-! # Sample commitments before the public binding digest in the two scalar proofs -/

namespace DeviceBinding.PSDatePm.Config

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal Session
open PSDate (Holder)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg GT : Type} (C : Config L N D k Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (w : Holder L Msg) (nonce : PluginNonce) (digest : (Fin N → BlsG1) → BindingDigest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1)) (base : BlsG1)

local notation "Addr" => Address GT L N D
local notation "Cache₃" => Table GT L N D
local notation "V" => View GT L N D k Msg
local notation "Trial" => Result GT L N D k Msg
local notation "Decor" => Family.Decorated 2 (Packet L N D k Msg)

def onTape (t : C.Tape) := digest (C.toConfig.vector w t.two.opening)

/-- Public statement before generating any presentation coins. -/
structure Request (L D : ℕ) (Msg : Type) where
  key : PS.Public BlsG2 L
  shown : Fin D → Msg
  nonce : PluginNonce
  nym : BlsG1

def publish : Request L D Msg := ⟨w.key,w.record ∘ C.rev,nonce,C.nym w⟩

def Request.atDigest (r : Request L D Msg) (d : BindingDigest) : PSDate.Config.Public L D Msg :=
  ⟨r.key,r.shown,r.nonce,d⟩

noncomputable def pairReal : ProbComp (BbsDate.Decorated (PSDate.Packet L N D Msg)) := do
  let t ← C.toConfig.tapes
  let a ← $ᵗ FieldWord
  let b ← $ᵗ FieldWord
  pure (C.toConfig.answer w nonce (digest (C.toConfig.vector w t.opening)) t cyclic
    (PSDate.Config.words a b))

noncomputable def pairSim (r : Request L D Msg) :
    ProbComp (BbsDate.Decorated (PSDate.Packet L N D Msg)) := do
  let a ← $ᵗ (Fin N → BLSScalar)
  let v := fun i => a i • C.pg.Y1
  C.toConfig.simulateAt (r.atDigest (digest v)) v e cyclic base

theorem pairComponents :
    C.pairReal w nonce digest cyclic =ᵈ
      ($ᵗ (Fin N → BLSScalar) >>= fun r =>
        C.toConfig.components e cyclic w nonce (digest (C.toConfig.vector w r)) r) := by
  unfold PSDate.Config.components PS.real PSDate.Privacy.date
  simp only [pairReal,PSDate.Config.tapes,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun op => ?_
  refine EvalDistEq.bind_right _ fun a => ?_
  refine EvalDistEq.bind_right _ fun t => ?_
  refine EvalDistEq.bind_right _ fun mask => ?_
  exact EvalDistEq.bind_bind_swap ($ᵗ PSDate.Privacy.Board C.date) ($ᵗ FieldWord)
    fun d ha => do
      let hb ← $ᵗ FieldWord
      pure (C.toConfig.answer w nonce (digest (C.toConfig.vector w op)) ⟨op,a,t,mask,d⟩ cyclic
        (PSDate.Config.words ha hb))

theorem pairPrivacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) :
    C.pairReal w nonce digest cyclic =ᵈ C.pairSim e digest cyclic base (C.publish w nonce) := by
  refine (C.pairComponents e w nonce digest cyclic).trans ?_
  have equality := (C.toConfig.commitment_law cyclic w).bind_left
    (fun z => C.toConfig.simulateAt ((C.publish w nonce).atDigest (digest z)) z e cyclic base)
  rw [bind_map_left,bind_map_left] at equality
  refine EvalDistEq.trans ?_ equality
  exact EvalDistEq.bind_right _ fun u =>
    C.toConfig.at_opening e cyclic base w nonce (digest (C.toConfig.vector w u)) u gen ok.pair

end DeviceBinding.PSDatePm.Config
