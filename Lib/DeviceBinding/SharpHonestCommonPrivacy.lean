-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCommonClient

/-! Privacy for one of two actual enrollments. The observation
explicitly keeps the common issuer exponent, ordered attempt ledger,
optional replies and successful signing log in both experiments.
A refusal stops both experiments before the common nonce is drawn.
A wallet guard failure retains the preparation and unchanged cache. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

open OracleComp OracleSpec

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Table)
    [DecidableEq Address]

local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "C" => onCoins p d hash cyclic x policy i j nonce initial
local notation "L" => real p d hash cyclic x policy i j nonce initial

theorem refusal (side : Bool) (e f : BLSScalar) (miss : I e = none ∨ J f = none) :
    C side e f =
      pure (evidence p d x policy initial (receipts p x policy i j e f) (ledger i j e f),none) := by
  rcases miss with left | right
  · simp [onCoins,receipts,reply,entry,Holder.ask,left,proceed,decisionView]
  · cases h : I e <;>
      simp [onCoins,receipts,reply,entry,Holder.ask,h,right,proceed,decisionView]

theorem both (side : Bool) (e f : BLSScalar) (a b : Entry Raw)
    (hi : I e = some a) (hj : J f = some b)
    (ui : request policy i.raw i.point = some a.input)
    (uj : request policy j.raw j.point = some b.input) :
    C side e f = (do
      let n ← nonce
      let given := evidence p d x policy initial (some a.reply,some b.reply) (ledger i j e f)
      (fun z => (given,some (n,z))) <$> Privacy.observed p d n hash cyclic
        (choose (signedRow i a) (signedRow j b) side) x initial) := by
  have pair : receipts p x policy i j e f = (some a.reply,some b.reply) := by
    simp [receipts,reply,entry,Holder.ask,hi,hj]
  rw [onCoins,pair]
  simp only [proceed,ui,uj,map_bind,Functor.map_map,Privacy.observed]
  rfl

/-- The extension to nonempty priors is conditional only on the
one-presentation law, before attaching issuer evidence. -/
def RowEquality : Prop :=
  ∀ n a b, Ready p d a x → Ready p d b x → EqualAt p d hash cyclic x initial n a b

variable (setup : Setup p x)
    (left : Cleared p d policy i) (right : Cleared p d policy j)

include setup left right

theorem coin_equality (same : RowEquality p d hash cyclic x initial) (e f : BLSScalar) :
    C false e f =ᵈ C true e f := by
  by_cases stop : I e = none ∨ J f = none
  · rw [refusal p d hash cyclic x policy i j nonce initial false e f stop,
      refusal p d hash cyclic x policy i j nonce initial true e f stop]
  obtain ⟨ni,nj⟩ := not_or.mp stop
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp ni
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp nj
  obtain ⟨_,ui,wi⟩ := row_ready p d x policy setup i left e ha
  obtain ⟨_,uj,wj⟩ := row_ready p d x policy setup j right f hb
  rw [both p d hash cyclic x policy i j nonce initial false e f a b ha hb ui uj,
    both p d hash cyclic x policy i j nonce initial true e f a b ha hb ui uj]
  refine EvalDistEq.bind_right _ fun n => ?_
  exact EvalDistEq.map (same n (signedRow i a) (signedRow j b) wi wj)
    (fun z => (evidence p d x policy initial (some a.reply,some b.reply) (ledger i j e f),
      some (n,z)))

theorem real_equal (same : RowEquality p d hash cyclic x initial) :
    L false =ᵈ L true := by
  rw [real_law,real_law]
  exact EvalDistEq.bind_right _ fun e => EvalDistEq.bind_right _ fun f =>
    coin_equality p d hash cyclic x policy i j nonce initial setup left right same e f

theorem real_empty :
    real p d hash cyclic x policy i j nonce (fun _ => none) false =ᵈ
      real p d hash cyclic x policy i j nonce (fun _ => none) true :=
  real_equal p d hash cyclic x policy i j nonce _ setup left right
    (empty_equal p d hash cyclic x)


end DeviceBinding.SharpDate.Honest.Online.Common
