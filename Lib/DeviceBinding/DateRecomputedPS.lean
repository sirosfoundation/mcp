-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DatePreparedPS
import DeviceBinding.DateReplay

/-! # Recomputing the DATE digest on the Pointcheval–Sanders commitment vector

The wallet reads both actual tagged cells even when both were occupied.
An observer of the public output can recompute the nonce, issuer,
disclosures and input to the digest, and the verifier can repeat its
queries without changing the table. No release is lost. -/

namespace DeviceBinding.DateComparison
open AcceptedTranscript Star Socket Socket.Credential OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT : Type}
  (C : PSDate.Config L N D Msg)
  [AddCommGroup GT] [Module BLSScalar GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
  (w : PSDate.Holder L Msg) (nonce : PluginNonce)
  (d : PSDate.Config.Recipe L N)

local notation "Trial" => PSDate.Config.Result GT L N D Msg
local notation "V" => C.setting e

def packetOf (z : Trial) : Result (PSDate.Address GT L N D) (PSDate.Packet L N D Msg) :=
  (z.1.map Prod.fst,z.2)

variable [DecidableEq (PSDate.Address GT L N D)] (start : PSDate.Config.Table GT L N D)

theorem ps_rebuilt_stable (ok : C.Valid w e) {z : Trial}
    (hz : z ∈ support (C.rebuilt e cyclic w nonce d start)) :
    Stable V start (packetOf z) ∧
    ∃ o, z.1 = some o ∧ o.1.1.issuer = w.key ∧ o.1.1.nonce = nonce ∧
      o.1.1.disclosed = w.record ∘ C.rev ∧
      o.1.1.digest = d o.1.1.issuer C.context o.1.1.nonce o.1.1.commitments ∧
      (∀ i, (V).hashOf i o.1 = o.2 i) := by
  rw [PSDate.Config.rebuilt,support_map] at hz
  obtain ⟨v,hv,rfl⟩ := hz
  rw [mem_support_bind_iff] at hv
  obtain ⟨t,ht,hr⟩ := hv
  let h := d w.key C.context nonce (C.vector w t.opening)
  have read : v ∈ support (C.twoRead e cyclic w nonce h start) := by
    rw [PSDate.Config.twoRead,mem_support_bind_iff]
    exact ⟨t,ht,hr⟩
  have hashes := (C.table_support e cyclic w nonce h ok start read).2.1
  refine ⟨ps_replay e C cyclic w nonce h ok start read,v.1,rfl,?_,?_,?_,?_,fun i => (hashes i).1⟩ <;>
    simp only [PSDate.Config.readPacket,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hr <;>
    obtain ⟨_,_,_,_,rfl⟩ := hr <;> rfl

theorem ps_rebuilt_decision (ok : C.Valid w e) :
    Pr{let z ← recorded V (packetOf <$> C.rebuilt e cyclic w nonce d start)}[
      z.2.1 ≠ some true] = 0 := by
  have stable : ∀ z ∈ support (packetOf <$> C.rebuilt e cyclic w nonce d start), Stable V start z := by
    intro z h
    rw [support_map] at h
    obtain ⟨a,ha,rfl⟩ := h
    exact (ps_rebuilt_stable C e cyclic w nonce d start ok ha).1
  rw [failure_eq _ start _ stable,prEvent_map]
  apply (prEvent_eq_zero_iff _ _).mpr
  intro out hout
  obtain ⟨o,h,_⟩ := (ps_rebuilt_stable C e cyclic w nonce d start ok hout).2
  simp [packetOf,h]

end DeviceBinding.DateComparison
