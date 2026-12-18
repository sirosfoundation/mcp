-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorKernel
import DeviceBinding.SharpPriorClient

/-! The two-request audit on a fixed prior. Both signing attempts
are retained in order. The public count and completion bit depend on
the initial table, nonce, packet and final cache at the given public
parameters, request and digest rule. -/

namespace DeviceBinding.SharpDate.Privacy.SameDateShow.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type}
def publicCountBit (p : Parameters) (d : Request) (hash : Digest) (initial : Honest.Table)
    (presented : Option (PluginNonce × Honest.Result)) : ProbComp (ℕ × Bool) :=
  match presented with
  | none => pure (0,false)
  | some (n,y) => fromResult p d n hash initial y

def publicDisplay (hash : Digest) (z : Common.View Raw) :
    ProbComp (IssuerView Raw × ℕ × Bool) :=
  Prod.mk (observe z) <$> publicCountBit z.1.params z.1.request hash z.1.initial
    (z.2.map fun a => (a.1,a.2.1.2))

def fill (hash : Digest) (z : Common.View Raw) : ProbComp (Common.View Raw × ℕ × Bool) :=
  match z.2 with
  | none => pure (z,0,false)
  | some (n,u) => Prod.mk z <$> fromResult z.1.params z.1.request n hash z.1.initial u.1.2

theorem display_fill (hash : Digest) (z : Common.View Raw) :
    (fun v => (observe v.1,v.2)) <$> fill hash z = publicDisplay hash z := by
  rcases z with ⟨e,(_|⟨n,u⟩)⟩ <;>
    simp only [fill,publicDisplay,Option.map,publicCountBit,map_pure,Functor.map_map]

section Coins
variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Common.Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Honest.Table) (side : Bool) [DecidableEq Address]
local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "A" => Common.Prior.auditCoins p d hash cyclic x policy i j nonce initial side
local notation "O" => Common.onCoins p d hash cyclic x policy i j nonce initial side

variable (setup : Setup p x)
    (left : Common.Cleared p d policy i) (right : Common.Cleared p d policy j)
include setup left right

theorem coin_bit (e f : BLSScalar) :
    withBit <$> A e f =ᵈ (O e f >>= fill hash) := by
  by_cases stop : I e = none ∨ J f = none
  · rw [Common.Prior.audit_refused p d hash cyclic x policy i j nonce initial side e f stop,
      Common.refusal p d hash cyclic x policy i j nonce initial side e f stop,map_pure,pure_bind]
    exact EvalDistEq.rfl
  obtain ⟨ni,nj⟩ := not_or.mp stop
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp ni
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp nj
  obtain ⟨_,ui,wi⟩ := Common.row_ready p d x policy setup i left e ha
  obtain ⟨_,uj,wj⟩ := Common.row_ready p d x policy setup j right f hb
  rw [Common.Prior.audit_issued p d hash cyclic x policy i j nonce initial side e f a b ha hb ui uj,
    Common.both p d hash cyclic x policy i j nonce initial side e f a b ha hb ui uj,map_bind,bind_assoc]
  apply EvalDistEq.bind_right
  intro n
  let w := Common.choose (Common.signedRow i a) (Common.signedRow j b) side
  have ready : Ready p d w x := by cases side <;> [exact wi; exact wj]
  let given := Common.evidence p d x policy initial (some a.reply,some b.reply) (Common.ledger i j e f)
  let tag (u : Observation × ℕ × Bool) : Common.View Raw × ℕ × Bool :=
      ((given,some (n,Privacy.scored p d n hash x u.1)),u.2)
  have matched := (wallet_bit p d n hash cyclic w initial x ready).map tag
  simp only [Functor.map_map,map_bind,appendStep] at matched
  simp only [Functor.map_map,Privacy.observed,bind_map_left]
  exact matched

theorem fixed_bit :
    withBit <$> Common.Prior.auditReal p d hash cyclic x policy i j nonce initial side =ᵈ
      (Common.real p d hash cyclic x policy i j nonce initial side >>= fill hash) := by
  simp only [Common.Prior.auditReal_law,Common.real_law,map_bind,bind_assoc]
  exact EvalDistEq.bind_right _ fun e => EvalDistEq.bind_right _ fun f =>
    coin_bit p d hash cyclic x policy i j nonce initial side setup left right e f

theorem display_law :
    display <$> Common.Prior.auditReal p d hash cyclic x policy i j nonce initial side =ᵈ
      (Common.real p d hash cyclic x policy i j nonce initial side >>= publicDisplay hash) := by
  have law := (fixed_bit p d hash cyclic x policy i j nonce initial side setup left right).map
    (fun v => (observe v.1,v.2))
  rw [Functor.map_map,map_bind] at law
  simp only [display_fill] at law
  exact law

theorem real_equal :
    display <$> Common.Prior.auditReal p d hash cyclic x policy i j nonce initial false =ᵈ
      display <$> Common.Prior.auditReal p d hash cyclic x policy i j nonce initial true := by
  have first := display_law p d hash cyclic x policy i j nonce initial false setup left right
  have second := display_law p d hash cyclic x policy i j nonce initial true setup left right
  have equal := Common.real_prior p d hash cyclic x policy i j nonce initial setup left right
  exact first.trans ((equal.bind_left (publicDisplay hash)).trans second.symm)

end Coins
end DeviceBinding.SharpDate.Privacy.SameDateShow.Prior
