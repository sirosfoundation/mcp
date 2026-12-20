-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyAuditKernel

/-! The two-request audit on an empty cache. The issuer sees its
ordinary evidence, the final cache, the number of replay runs and
one completion bit. No saved replies or recovery report are added. -/

namespace DeviceBinding.SharpDate.Privacy.SameDateShow
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec Honest Honest.Online
open Sampled (Scope)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type}
def withBit (z : Common.AuditView Raw) : Common.View Raw × ℕ × Bool :=
  (z.1,z.2.2,returned z.2.1)

def display (z : Common.AuditView Raw) : IssuerView Raw × ℕ × Bool :=
  (auditObserve z,z.2.2,returned z.2.1)

theorem display_iff (z : Common.AuditView Raw) :
    (display z).2.2 ↔ Common.Complete z := returned_iff z

def fill (hash : Digest) (z : Common.View Raw) : ProbComp (Common.View Raw × ℕ × Bool) :=
  match z.2 with
  | none => pure (z,0,false)
  | some (n,u) => Prod.mk z <$> fromResult z.1.params z.1.request n hash u.1.2

section Coins
variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Common.Holder Raw)
    (nonce : ProbComp PluginNonce) (side : Bool) [DecidableEq Address]
local notation "E" => (fun _ : Address => (none : Option FieldWord))
local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "A" => Common.auditCoins p d hash cyclic x policy i j nonce side
local notation "O" => Common.onCoins p d hash cyclic x policy i j nonce E side

variable (setup : Setup p x)
    (left : Common.Cleared p d policy i) (right : Common.Cleared p d policy j)
include setup left right

theorem coin_bit (e f : BLSScalar) :
    withBit <$> A e f =ᵈ (O e f >>= fill hash) := by
  by_cases stop : I e = none ∨ J f = none
  · rw [Common.audit_refused p d hash cyclic x policy i j nonce side e f stop,
      Common.refusal p d hash cyclic x policy i j nonce E side e f stop,map_pure,pure_bind]
    exact EvalDistEq.rfl
  obtain ⟨ni,nj⟩ := not_or.mp stop
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp ni
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp nj
  obtain ⟨_,ui,wi⟩ := Common.row_ready p d x policy setup i left e ha
  obtain ⟨_,uj,wj⟩ := Common.row_ready p d x policy setup j right f hb
  rw [Common.audit_issued p d hash cyclic x policy i j nonce side e f a b ha hb ui uj,
    Common.both p d hash cyclic x policy i j nonce E side e f a b ha hb ui uj,map_bind,bind_assoc]
  apply EvalDistEq.bind_right
  intro n
  let w := Common.choose (Common.signedRow i a) (Common.signedRow j b) side
  have ready : Ready p d w x := by cases side <;> [exact wi; exact wj]
  let given := Common.evidence p d x policy E (some a.reply,some b.reply) (Common.ledger i j e f)
  let tag (u : Observation × ℕ × Bool) : Common.View Raw × ℕ × Bool :=
      ((given,some (n,Privacy.scored p d n hash x u.1)),u.2)
  have matched := (wallet_bit p d n hash cyclic w x ready).map tag
  simp only [Functor.map_map,map_bind,appendStep] at matched
  simp only [Functor.map_map,Privacy.observed,bind_map_left]
  exact matched

theorem fixed_bit :
    withBit <$> Common.auditReal p d hash cyclic x policy i j nonce side =ᵈ
      (Common.real p d hash cyclic x policy i j nonce E side >>= fill hash) := by
  simp only [Common.auditReal_law,Common.real_law,map_bind,bind_assoc]
  exact EvalDistEq.bind_right _ fun e => EvalDistEq.bind_right _ fun f =>
    coin_bit p d hash cyclic x policy i j nonce side setup left right e f

end Coins

variable (b : Fixture.Basis) (s : Scope) [DecidableEq Address]
local notation "R" => PairTest.registration b
local notation "I" => PairTest.first b
local notation "J" => SameDate.other b
local notation "A" => Common.sampleAudit s R I J
local notation "T" => Common.sampled s R I J
variable (hs : ∀ p, s.range p = Fixture.request)
    (empty : ∀ p, (PairTest.registration b).Installed p → s.prior p = fun _ => none)
include hs empty

theorem sampled_bit (side : Bool) :
    withBit <$> A side =ᵈ (T side >>= fill s.hash) := by
  rw [Common.sampleAudit_law,Common.sampled_law,map_bind,bind_assoc]
  apply EvalDistEq.bind_right
  intro k
  let p := (R).parameters k
  obtain ⟨left,right⟩ := SameDate.admitted b s hs p ((R).installed k)
  unfold Common.atKey
  dsimp only
  rw [empty _ ((R).installed k)]
  exact fixed_bit p (s.range p) s.hash (R).cyclic k ((R).policy p)
    (Common.holderAt I p) (Common.holderAt J p) (s.nonce p) side ((R).setup k) left right

theorem issuer_bit :
    display <$> A false =ᵈ display <$> A true := by
  have joint := (sampled_bit b s hs empty false).trans
    (((Common.sampled_privacy s R I J (SameDate.admitted b s hs)).bind_left (fill s.hash)).trans
       (sampled_bit b s hs empty true).symm)
  have result := joint.map (fun v => (observe v.1,v.2))
  rw [Functor.map_map,Functor.map_map] at result
  exact result

end DeviceBinding.SharpDate.Privacy.SameDateShow
