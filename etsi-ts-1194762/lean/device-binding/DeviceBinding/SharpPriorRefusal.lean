-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorDisplay

/-! A refusal on at least one of the two calls for every pair of
signing draws. Both replies and the successful log are retained.
The audit makes no presentation and leaves the prior intact. -/

namespace DeviceBinding.SharpDate.Privacy.SameDateShow.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Common.Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Honest.Table) (side : Bool) [DecidableEq Address]
    (h : ∀ e f, issue p x policy i.raw i.point e = none ∨
      issue p x policy j.raw j.point f = none)
include h
local notation "A" => Common.Prior.auditReal p d hash cyclic x policy i j nonce initial

theorem forced_display :
    display <$> A side =ᵈ
      (Common.real p d hash cyclic x policy i j nonce initial side >>= publicDisplay hash) := by
  simp only [Common.Prior.auditReal_law,Common.real_law,map_bind,bind_assoc]
  refine EvalDistEq.bind_right _ fun e => EvalDistEq.bind_right _ fun f => ?_
  rw [Common.Prior.audit_refused p d hash cyclic x policy i j nonce initial side e f (h e f),
    Common.refusal p d hash cyclic x policy i j nonce initial side e f (h e f),map_pure,pure_bind]
  simp only [publicDisplay,Option.map,publicCountBit,map_pure]
  exact EvalDistEq.rfl

theorem forced_equal : display <$> A false =ᵈ display <$> A true := by
  simp only [Common.Prior.auditReal_law,map_bind]
  refine EvalDistEq.bind_right _ fun e => EvalDistEq.bind_right _ fun f => ?_
  rw [Common.Prior.audit_refused p d hash cyclic x policy i j nonce initial false e f (h e f),
    Common.Prior.audit_refused p d hash cyclic x policy i j nonce initial true e f (h e f)]

theorem forced_zero {z} (hz : z ∈ support (A side)) :
    z.1.2 = none ∧ z.2.1 = none ∧ z.2.2 = 0 ∧ (display z).1.2.2 = initial ∧
    ¬ Common.Complete z := by
  rw [Common.Prior.auditReal_law,mem_support_bind_iff] at hz
  obtain ⟨e,_,hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨f,_,hz⟩ := hz
  rw [Common.Prior.audit_refused p d hash cyclic x policy i j nonce initial side e f (h e f),
    support_pure,Set.mem_singleton_iff] at hz
  subst z
  exact ⟨rfl,rfl,rfl,rfl,fun ⟨u,bad,_⟩ => Option.some_ne_none u bad.symm⟩

end DeviceBinding.SharpDate.Privacy.SameDateShow.Prior
