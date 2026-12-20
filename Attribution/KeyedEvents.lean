-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpMixClaims
import DeviceBinding.SharpVecReport

/-! Inspect one actual keyed report. Each test uses the same returned siblings.
The challenger alone supplies the signing key and successful log. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec
open Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (x : BLSScalar) {Raw T : Type} (encode : T → PluginNonce)

abbrev Scored (L N D k : ℕ) (T Raw : Type) := (T × Saved L N D k) × Log L Raw
abbrev ReplayProof (L N k : ℕ) := ∀ i, Proofs L N k i

def issuedCandidate (v : Socket.Credential.Vector BLSScalar L (scheme p).Auth) :
    Honest.Credential L :=
  ⟨v.witness.tag,v.witness.exponent,v.witness.holder,v.values⟩

variable (z : Scored L N D k T Raw)
local notation "n₀" => (encode (Prod.fst (Prod.fst z)))
local notation "o₀" => (Prod.fst (Prod.fst (Prod.snd (Prod.fst z))))
local notation "X" => (WithPm.frame p n₀ hash pm)
local notation "K" => (WithPm.credential p n₀ hash pm)
local notation "F" => (WithPm.family p n₀ hash pm)

/-- A valid keyed authentication, with the recovered holder scalar, for a
holder point and full field vector absent together from the successful log.
There is no policy or nonzero filter on the proposed holder here. -/
def PairForgery : Prop :=
  ∃ b v, z.1.2.2 = some b ∧ (K).read o₀ (auth b) = .inl v ∧
    Keyed.FreshPair p x z.2 (issuedCandidate p v)

/-- A different opening at a wired position of the original report. -/
def OpeningConflict : Prop :=
  ∃ b v a c, z.1.2.2 = some b ∧ (K).read o₀ (auth b) = .inl v ∧
    (X).Conflict o₀ v ((F).read o₀ (siblings b)) a c

/-- Only the DATE reader can produce a local exceptional result. -/
def DateException : Prop :=
  ∃ b r, z.1.2.2 = some b ∧
    p.date.extract p.bases.pg ((input p n₀ hash o₀).date p.date)
      (o₀).packet.date (siblings b).1 = .inr r ∧ Keyed.PedTest p r

def IssuerException : Prop :=
  ∃ b y, z.1.2.2 = some b ∧ (K).read o₀ (auth b) = .inr (.inl y) ∧ y • p.bases.issuerBase = p.issuer

def NumeratorException : Prop :=
  ∃ b h m, z.1.2.2 = some b ∧ (K).read o₀ (auth b) = .inr (.inr (h,m)) ∧
    signedPoint p.bases (h • p.bases.holderBase) m = 0

private theorem date_only (b : ReplayProof L N k) :
    (X).PluginFault o₀ ((F).read o₀ (siblings b)) ↔
      ∃ r, p.date.extract p.bases.pg ((input p n₀ hash o₀).date p.date)
        (o₀).packet.date (siblings b).1 = .inr r ∧ Keyed.PedTest p r := by
  constructor
  · rintro ⟨i,r,hit,h⟩
    fin_cases i
    · exact ⟨r,hit,h⟩
    · exact (show Empty from r).elim
  · rintro ⟨r,hit,h⟩
    exact ⟨0,r,hit,h⟩

/-- Exact union on every output, including missing siblings. Local tests
can also hold on a forgery, so the five marginal probabilities need not add
with equality. -/
theorem provider_iff (setup : Setup p x) :
    ProviderWin p hash pm x encode z ↔
      PairForgery p hash pm x encode z ∨
      (OpeningConflict p hash pm encode z ∨ DateException p hash encode z) ∨
      IssuerException p hash pm encode z ∨ NumeratorException p hash pm encode z := by
  constructor
  · rintro ⟨b,hb,(⟨v,hv,verified,absent⟩ | ⟨e,he,bad⟩ | plugin | ⟨v,a,c,hv,conflict⟩)⟩
    · exact .inl ⟨b,v,hb,hv,⟨verified.1,verified.2.1,verified.2.2⟩,absent⟩
    · change p.bases.tests (x • p.bases.issuerBase) e at bad
      rw [← setup.key] at bad
      rcases e with y | ⟨h,m⟩
      · exact .inr (.inr (.inl ⟨b,y,hb,he,bad⟩))
      · exact .inr (.inr (.inr ⟨b,h,m,hb,he,bad⟩))
    · obtain ⟨r,hit,ok⟩ := (date_only p hash pm encode z b).mp plugin
      exact .inr (.inl (.inr ⟨b,r,hb,hit,ok⟩))
    · exact .inr (.inl (.inl ⟨b,v,a,c,hb,hv,conflict⟩))
  · rintro (⟨b,v,hb,hv,verified,absent⟩ | (⟨b,v,a,c,hb,hv,clash⟩ | ⟨b,r,hb,hit,ok⟩) |
       ⟨b,y,hb,he,key⟩ | ⟨b,h,m,hb,he,zero⟩)
    · exact ⟨b,hb,.inl ⟨v,hv,⟨verified.tag,verified.factor,verified.signature⟩,absent⟩⟩
    · exact ⟨b,hb,.inr (.inr (.inr ⟨v,a,c,hv,clash⟩))⟩
    · exact ⟨b,hb,.inr (.inr (.inl ((date_only p hash pm encode z b).mpr ⟨r,hit,ok⟩)))⟩
    · exact ⟨b,hb,.inr (.inl ⟨.inl y,he,key.trans setup.key⟩)⟩
    · exact ⟨b,hb,.inr (.inl ⟨.inr (h,m),he,zero⟩)⟩

end DeviceBinding.SharpVec.WithPm.Mixed
