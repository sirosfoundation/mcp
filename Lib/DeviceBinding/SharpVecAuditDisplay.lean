-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecAuditKernel
import DeviceBinding.SharpVecCapped

/-! The two-request audit on a fixed prior. Both signing attempts
are retained in order. The public count and completion bit depend on
the initial table, nonce, packet and final cache at the given public
parameters, request and digest rule. -/

namespace DeviceBinding.SharpVec.Privacy.Audit
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Raw : Type}
def publicCountBit (p : Config L N D) (hash : Digest L N D) (initial : Honest.Table L N D)
    (presented : Option (PluginNonce × Honest.Result L N D)) : ProbComp (ℕ × Bool) :=
  match presented with
  | none => pure (0,false)
  | some (n,y) => fromResult p n hash initial y

def display (z : Common.AuditView L N D Raw) : Common.View L N D Raw × ℕ × Bool :=
  (z.1,z.2.2,(z.2.1.bind Prod.snd).isSome)

def publicDisplay (hash : Digest L N D) (z : Common.View L N D Raw) :
    ProbComp (Common.View L N D Raw × ℕ × Bool) :=
  Prod.mk z <$> publicCountBit z.1.params hash z.1.initial
    (z.2.map fun a => (a.1,a.2.1.2))

section Coins
variable (p : Config L N D) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) (policy : Policy L Raw) (i j : Common.Holder L Raw)
    (nonce : ProbComp PluginNonce) (initial : Honest.Table L N D) (side : Bool) [DecidableEq (Address L N D)]
local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "A" => Common.auditCoins p hash cyclic x policy i j nonce initial side
local notation "O" => Common.onCoins p hash cyclic x policy i j nonce initial side

variable (setup : Setup p x)
    (left : Common.Cleared p policy i) (right : Common.Cleared p policy j)
include setup left right

theorem coin_bit (e f : BLSScalar) :
    display <$> A e f =ᵈ (O e f >>= publicDisplay hash) := by
  by_cases stop : I e = none ∨ J f = none
  · rw [Common.audit_refused p hash cyclic x policy i j nonce initial side e f stop,
      Common.refusal p hash cyclic x policy i j nonce initial side e f stop,map_pure,pure_bind]
    exact EvalDistEq.rfl
  obtain ⟨ni,nj⟩ := not_or.mp stop
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp ni
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp nj
  obtain ⟨_,ui,wi⟩ := Common.row_ready p x policy setup i left e ha
  obtain ⟨_,uj,wj⟩ := Common.row_ready p x policy setup j right f hb
  rw [Common.audit_issued p hash cyclic x policy i j nonce initial side e f a b ha hb ui uj,
    Common.both p hash cyclic x policy i j nonce initial side e f a b ha hb ui uj,map_bind,bind_assoc]
  apply EvalDistEq.bind_right
  intro n
  let w := Common.choose (Common.signedRow i a) (Common.signedRow j b) side
  have ready : Ready p w x := by cases side <;> [exact wi; exact wj]
  let given := Common.evidence p x policy initial (some a.reply,some b.reply) (Common.ledger i j e f)
  let tag (u : Observation L N D × ℕ × Bool) : Common.View L N D Raw × ℕ × Bool :=
      ((given,some (n,Privacy.scored p n hash x u.1)),u.2)
  have matched := (wallet_bit p n hash cyclic w initial x ready).map tag
  simp only [Functor.map_map,map_bind,appendStep] at matched
  simp only [Functor.map_map,Privacy.observed,bind_map_left]
  simp only [publicDisplay,Option.map_some,publicCountBit]
  exact matched

theorem display_law :
    display <$> Common.auditReal p hash cyclic x policy i j nonce initial side =ᵈ
      (Common.real p hash cyclic x policy i j nonce initial side >>= publicDisplay hash) := by
  simp only [Common.auditReal_law,Common.real_law,map_bind,bind_assoc]
  exact EvalDistEq.bind_right _ fun e => EvalDistEq.bind_right _ fun f =>
    coin_bit p hash cyclic x policy i j nonce initial side setup left right e f

theorem choice_equal (same : Common.Matched p policy i j) :
    display <$> Common.auditReal p hash cyclic x policy i j nonce initial false =ᵈ
      display <$> Common.auditReal p hash cyclic x policy i j nonce initial true := by
  have first := display_law p hash cyclic x policy i j nonce initial false setup left right
  have second := display_law p hash cyclic x policy i j nonce initial true setup left right
  have equal := Common.real_equal p hash cyclic x policy i j nonce initial setup left right same
  exact first.trans ((equal.bind_left (publicDisplay hash)).trans second.symm)

end Coins
end DeviceBinding.SharpVec.Privacy.Audit
