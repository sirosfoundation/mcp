-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmBoundFresh
import DeviceBinding.PSDatePmBoundCensor

/-! # Prior-table simulation of the PS triple on recomputed public commitments -/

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

variable [DecidableEq (Address GT L N D)] (start : Table GT L N D)
local notation "flag" => (clash start (Msg := Msg) (k := k))

noncomputable def boundRead : ProbComp Trial :=
  C.readVarying e w nonce cyclic (C.onTape w digest) start

noncomputable def boundAfter (r : Request L D Msg) : ProbComp Trial :=
  (defaultOn flag (none,start) ∘ completeView start) <$> C.boundSim e digest cyclic base r

theorem bound_censor (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) :
    censor flag <$> C.boundRead e w nonce digest cyclic start =ᵈ
      (censor flag ∘ completeView start) <$> C.boundSim e digest cyclic base (C.publish w nonce) :=
  (C.variable_censored e w nonce cyclic start (C.onTape w digest) ok).trans
    ((C.boundPrivacy e w nonce digest cyclic base gen ok).map _)

theorem bound_stopped (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) :
    defaultOn flag (none,start) <$> C.boundRead e w nonce digest cyclic start =ᵈ
      C.boundAfter e digest cyclic base start (C.publish w nonce) := by
  have E := (C.bound_censor e w nonce digest cyclic base start gen ok).map
    (fun v => v.getD (none,start))
  rw [Functor.map_map,Functor.map_map] at E
  exact E

theorem bound_distance (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) :
    tv (C.boundRead e w nonce digest cyclic start)
      (C.boundAfter e digest cyclic base start (C.publish w nonce)) =
      Pr{let t ← C.tapes}[C.keep t.mask = true ∧
        Touched start (C.queries e w nonce (C.onTape w digest t) t cyclic)] := by
  let : MeasurableSpace Trial := ⊤
  refine Eq.trans ?_ (C.variable_probability e w nonce cyclic start (C.onTape w digest) ok)
  refine Eq.trans ?_ (tv_defaultOn flag _ (none,start) not_false)
  exact measureETVDist_congr EvalDistEq.rfl
    (C.bound_stopped e w nonce digest cyclic base start gen ok).symm

theorem bound_prior (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) {prior : Finset Addr} (h : ∀ d, C.Covers start nonce d prior) :
    tv (C.boundRead e w nonce digest cyclic start)
      (C.boundAfter e digest cyclic base start (C.publish w nonce)) ≤
        (prior.card : ℝ≥0∞) / blsOrder :=
  (C.bound_distance e w nonce digest cyclic base start gen ok).trans_le
    (C.variable_touched e w nonce cyclic (C.onTape w digest) start ok.count h)

include base in
theorem bound_two (gen : Function.Surjective fun a : BLSScalar => a • base)
    (u : Holder L Msg) (ok : C.Valid e w) (ok' : C.Valid e u)
    (same : C.publish w nonce = C.publish u nonce)
    {prior : Finset Addr} (h : ∀ d, C.Covers start nonce d prior) :
    tv (C.boundRead e w nonce digest cyclic start)
      (C.boundRead e u nonce digest cyclic start) ≤ (prior.card : ℝ≥0∞) / blsOrder := by
  refine (tv_of_censor flag ?_).trans
    ((C.variable_probability e w nonce cyclic start (C.onTape w digest) ok).trans_le
      (C.variable_touched e w nonce cyclic (C.onTape w digest) start ok.count h))
  refine (C.bound_censor e w nonce digest cyclic base start gen ok).trans ?_
  rw [same]
  exact (C.bound_censor e u nonce digest cyclic base start gen ok').symm

end DeviceBinding.PSDatePm.Config
