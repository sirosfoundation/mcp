-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyHolder
import Socket.Credential.FamilyPrefix
import DeviceBinding.SharpPmVerifier
import DeviceBinding.SharpPmForward

/-! The two predicate readers and the holder credential explain one
successful record. Freshness tests the joint holder and message vector.
This field-level statement makes no injectivity assumption on raw messages. -/

namespace DeviceBinding.SharpVec.WithPm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Socket.Credential Honest Honest.Online
variable {Raw : Type}
local notation "V" => (setting p n hash pm)
local notation "X" => (frame p n hash pm)
local notation "K" => (credential p n hash pm)
local notation "F" => (family p n hash pm)

abbrev Saved (L N D k : ℕ) := Out L N D k × Option (∀ i, Proofs L N k i)

def subject (a : Entry L Raw) := a.input.1
def values (a : Entry L Raw) := a.input.2
def holderOf (a : (scheme p).Auth) := a.holder • p.bases.holderBase

variable (x : BLSScalar) (log : Log L Raw) (s : Saved L N D k)

def Delivered : Prop :=
  ∃ b v a, s.2 = some b ∧
    (X).Picked subject values log (holderOf p) ((K).read s.1.1 (auth b)) v a ∧
    (∀ j ∈ (X).disclosed s.1.1, a.input.2 j.1 = j.2) ∧
    (X).JointWitness x s.1.1 v ((F).read s.1.1 (siblings b))

/-- The scored alternative is a verified authentication of an unlogged
holder/vector, a tested local exception or conflicting openings. -/
def Residual : Prop :=
  ∃ b, s.2 = some b ∧
    ((X).HolderFresh subject values log (holderOf p) x ((K).read s.1.1 (auth b)) ∨
      (X).Alternative x s.1.1 ((K).read s.1.1 (auth b)) ((F).read s.1.1 (siblings b)))

theorem classify (accepted : Accepted p n hash pm x s.1)
    (found : Blocks.collected (V) slots s.1 s.2)
    (logged : ∀ a ∈ log, admits p pm a.input.2) :
    Delivered p n hash pm x log s ∨ Residual p n hash pm x log s := by
  obtain ⟨b,hb,pairs⟩ := found
  obtain ⟨c,f⟩ := credentials p n hash pm s.1 b pairs
  have gate := ((decision p n hash pm x _).mp accepted).2
  rcases Blocks.issuedForHolder (K) (F) x s.1.1 (auth b) (siblings b) subject values log
    (holderOf p) gate c f (wired p n hash pm s.1.1) p.layout.unique logged
    (policy p n hash pm s.1.1) with
    ⟨v,a,hit,d,ok⟩ | fresh | clash | alt
  · exact .inl ⟨b,v,a,hb,hit,d,ok⟩
  · exact .inr ⟨b,hb,.inl fresh⟩
  · obtain ⟨_,_,_,_,_,_,diff,eq⟩ := clash
    exact False.elim (diff eq)
  · exact .inr ⟨b,hb,.inr alt⟩

end DeviceBinding.SharpVec.WithPm
