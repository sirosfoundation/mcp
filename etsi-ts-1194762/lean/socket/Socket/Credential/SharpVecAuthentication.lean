-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SharpVecHolder

namespace Socket.Credential.SharpVec

open Star

variable {F G : Type} {L N D : ℕ} [Field F] [AddCommGroup G] [Module F G]

/-- The credential scheme depends on the issuer and the signed bases.
Changing disclosure selections does not change the signing key or its test. -/
abbrev Evidence (F : Type) (L : ℕ) := F ⊕ (F × (Fin L → F))

def Bases.tests (b : Bases G L) (pk : G) : Evidence F L → Prop
  | .inl y => y • b.issuerBase = pk
  | .inr hv => signedPoint b (hv.1 • b.holderBase) hv.2 = 0

def Bases.scheme (b : Bases G L) : Scheme F L where
  Key := F
  Public := G
  Domain := Unit
  Auth := BbsSharp.Authentication F G
  Failure := Evidence F L
  pk x := x • b.issuerBase
  domain _ := ()
  verifies x _ m a :=
    a.tag ≠ 0 ∧ x + a.exponent ≠ 0 ∧
    (x + a.exponent) • a.tag = signedPoint b (a.holder • b.holderBase) m
  failed x _ := b.tests (x • b.issuerBase)

variable (s : Statement F G L N D) (a b : Proof F L N)
    (u v : BbsSharp.HolderProof F)
local notation "W" => read a b
local notation "H" => BbsSharp.holderRead u v - W.2.2.2.1

def authentication : BbsSharp.Authentication F G :=
  ⟨(W.2.2.1 / W.2.1) • s.points.A, W.1, H⟩

def vector : Vector F L (BbsSharp.Authentication F G) :=
  ⟨List.ofFn fun j => (W.2.2.2.2.1 (s.layout.pos j), W.2.2.2.2.2 j),
   W.2.2.2.2.1, authentication s a b u v⟩

def reader [DecidableEq F] : (s.bases.scheme (F := F)).Result :=
  if W.2.1 = 0 then .inr (.inl (-W.1))
  else if W.2.2.1 = 0 then .inr (.inr (H, W.2.2.2.2.1))
  else .inl (vector s a b u v)

variable [DecidableEq G] (x : F)
    (ha : (compact s).TranscriptPair s a b)
    (hu : (holderCompact s).TranscriptPair s u v) (keyed : s.points.B = x • s.points.A)

include ha hu keyed

theorem factors :
    (x + W.1) • s.points.A = W.2.1 • s.points.D ∧
    signedPoint s.bases ((H) • s.bases.holderBase) W.2.2.2.2.1 =
      W.2.2.1 • s.points.D := by
  obtain ⟨hf,hs,_⟩ := (represents s _).mp (pair_represents s a b ha)
  constructor
  · rw [add_smul, ← keyed, ← hf, neg_smul]
    abel
  · unfold signedPoint
    rw [sub_smul, holder_pair s u v hu]
    rw [show ∀ z r t : G, s.bases.constantPoint + (z - r) + t =
      s.bases.constantPoint + z - r + t from fun _ _ _ => by abel, ← hs]
    abel

theorem authenticated (r₁ : W.2.1 ≠ 0) (r₃ : W.2.2.1 ≠ 0) :
    (s.bases.scheme (F := F)).verifies x () W.2.2.2.2.1 (authentication s a b u v) := by
  obtain ⟨f,g⟩ := factors s a b u v x ha hu keyed
  obtain ⟨hA,hD⟩ := of_decide_eq_true ha.1
  refine ⟨smul_ne_zero (div_ne_zero r₃ r₁) hA, ?_, ?_⟩
  · change x + W.1 ≠ 0
    intro bad
    rw [bad, zero_smul] at f
    exact (smul_ne_zero r₁ hD) f.symm
  · change (x + W.1) • ((W.2.2.1 / W.2.1) • s.points.A) = _
    rw [smul_comm, f, smul_smul, div_mul_cancel₀ _ r₁]
    exact g.symm

end Socket.Credential.SharpVec
