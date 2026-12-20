-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmBoundFresh
import DeviceBinding.PSDatePmDirect

/-! # Public simulation with rehashed commitments and direct nonzero PM sampling -/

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

variable (h : 1 ≤ k)
noncomputable def directBoundFresh : ProbComp (Option Decor) :=
  C.directTapes h >>= fun t => C.freshAt w nonce (C.onTape w digest t) cyclic t

noncomputable def directBoundPlay : ProbComp (Option V) :=
  C.directTapes h >>= fun t => C.fresh e w nonce (C.onTape w digest t) cyclic t

noncomputable def directBoundSim (r : Request L D Msg) : ProbComp (Option V) :=
  Option.map (C.display e) <$> (C.pairSim e digest cyclic base r >>= C.directAttach h r.nym)

theorem directBoundFresh_law (ok : C.Valid e w) :
    C.directBoundFresh w nonce digest cyclic h =ᵈ
      (C.pairReal w nonce digest cyclic >>= C.directAttach h (C.nym w)) := by
  simp only [directBoundFresh,directTapes,freshAt,pairReal,onTape,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun t => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun a => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.bind_right _ fun b =>
    C.direct_attach_law e w nonce (digest (C.toConfig.vector w t.opening)) cyclic h ok t a b

theorem directBoundPlay_law (ok : C.Valid e w) :
    C.directBoundPlay e w nonce digest cyclic h =
      Option.map (C.display e) <$> C.directBoundFresh w nonce digest cyclic h := by
  simp only [directBoundPlay,directBoundFresh,freshAt,map_bind,map_pure]
  congr 1
  funext t
  unfold fresh
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext c
  split
  · exact congrArg (fun q => (pure (some
      (C.answer w nonce (C.onTape w digest t) t cyclic (words a b c),q)) : ProbComp _))
      (funext fun i => (C.readback e w nonce (C.onTape w digest t) t cyclic ok (words a b c) i).symm)
  · rfl

theorem directBoundPrivacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) :
    C.directBoundPlay e w nonce digest cyclic h =ᵈ C.directBoundSim e digest cyclic base h (C.publish w nonce) := by
  rw [C.directBoundPlay_law e w nonce digest cyclic h ok]
  exact ((C.directBoundFresh_law e w nonce digest cyclic h ok).trans
    ((C.pairPrivacy e w nonce digest cyclic base gen ok).bind_left
      (C.directAttach h (C.nym w)))).map (Option.map (C.display e))

end DeviceBinding.PSDatePm.Config
