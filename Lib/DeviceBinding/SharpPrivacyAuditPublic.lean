-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyAuditBit

/-! Factor the two-request, one-show audit through the ordinary
issuer view for any admitted registration with empty initial cache. -/

namespace DeviceBinding.SharpDate.Privacy.SameDateShow
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec Honest Honest.Online
open Sampled (Scope Inputs good)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- Only the public parameters, request, digest rule and optional
nonce, packet and cache enter the sampler. A refusal has no nonce.
The wallet guard may also stop after the nonce was drawn. -/
def publicCountBit (p : Parameters) (d : Request) (hash : Digest)
    (presented : Option (PluginNonce × Honest.Result)) : ProbComp (ℕ × Bool) :=
  match presented with
  | none => pure (0,false)
  | some (n,y) => fromResult p d n hash y

variable {Raw : Type}

/-- Retain all ordinary evidence while sampling the two additional
fields without the issuer secret, signing history or decision. -/
def publicDisplay (hash : Digest) (z : Common.View Raw) :
    ProbComp (IssuerView Raw × ℕ × Bool) :=
  Prod.mk (observe z) <$> publicCountBit z.1.params z.1.request hash
    (z.2.map fun a => (a.1,a.2.1.2))

theorem display_fill (hash : Digest) (z : Common.View Raw) :
    (fun v => (observe v.1,v.2)) <$> fill hash z = publicDisplay hash z := by
  rcases z with ⟨e,(_|⟨n,u⟩)⟩ <;>
    simp only [fill,publicDisplay,Option.map,publicCountBit,map_pure,Functor.map_map]

variable (s : Scope) (R : Registration Raw) (i j : Inputs Raw) [DecidableEq Address]
    (admission : ∀ p, R.Installed p → good s R i p ∧ good s R j p)
    (empty : ∀ p, R.Installed p → s.prior p = fun _ => none)
include admission empty

theorem sampled_fill (side : Bool) :
    withBit <$> Common.sampleAudit s R i j side =ᵈ
      (Common.sampled s R i j side >>= fill s.hash) := by
  rw [Common.sampleAudit_law,Common.sampled_law,map_bind,bind_assoc]
  apply EvalDistEq.bind_right
  intro k
  let p := R.parameters k
  obtain ⟨left,right⟩ := admission p (R.installed k)
  unfold Common.atKey
  dsimp only
  rw [empty _ (R.installed k)]
  exact fixed_bit p (s.range p) s.hash R.cyclic k (R.policy p)
    (Common.holderAt i p) (Common.holderAt j p) (s.nonce p) side (R.setup k) left right

theorem display_law (side : Bool) :
    display <$> Common.sampleAudit s R i j side =ᵈ
      (Common.sampled s R i j side >>= publicDisplay s.hash) := by
  have law := (sampled_fill s R i j admission empty side).map (fun v => (observe v.1,v.2))
  rw [Functor.map_map,map_bind] at law
  simp only [display_fill] at law
  exact law

end DeviceBinding.SharpDate.Privacy.SameDateShow
