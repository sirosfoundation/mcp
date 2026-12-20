-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.BbsSharpHolder

/-!
One hidden scalar. Validity and holder responses come from two separate
forks of the same original. The reader has no key sample and sees no log.
Two publicly testable alternatives depend only on fixed credential bases
and the issuer public key. Neither alternative is assigned a probability.
-/

namespace Socket.Credential.BbsSharp
open Star

variable {F G N : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Fixed issuer profile. Changing a proof, nonce or Pedersen commitment
does not change the credential verification or exception tests. -/
structure Bases (G : Type) where
  issuer : G
  holder : G
  constant : G
  attrBase : G

structure Authentication (F G : Type) where
  tag : G
  exponent : F
  holder : F

/-- Either a public-key scalar or the holder and value of a zero numerator. -/
abbrev Evidence (F : Type) := F ⊕ (F × F)

def Bases.tests (g : Bases G) (pk : G) : Evidence F → Prop
  | .inl y => y • g.issuer = pk
  | .inr hv => g.constant + hv.1 • g.holder + hv.2 • g.attrBase = 0

def Bases.scheme (g : Bases G) : Scheme F 1 where
  Key := F
  Public := G
  Domain := Unit
  Auth := Authentication F G
  Failure := Evidence F
  pk x := x • g.issuer
  domain _ := ()
  verifies x _ m a :=
    a.tag ≠ 0 ∧ x + a.exponent ≠ 0 ∧
    (x + a.exponent) • a.tag =
      g.constant + a.holder • g.holder + m 0 • g.attrBase
  failed x _ := g.tests (x • g.issuer)

variable (s : Statement F G N) (issuerBase : G)

def bases : Bases G := ⟨issuerBase, s.g, s.g0, s.g1⟩

variable (a b : Proof F) (u v : HolderProof F)

local notation "W" => read a b
local notation "H" => holderRead u v - W 4

def vector : Vector F 1 (Authentication F G) :=
  ⟨[(message W, opening W)], fun _ => message W,
    ⟨recoveredCredential s W, issuerExponent W, H⟩⟩

/-- The order matters if both extracted coordinates are zero. -/
def reader [DecidableEq F] : ((bases s issuerBase).scheme (F := F)).Result :=
  if W 1 = 0 then .inr (.inl (W 0))
  else if W 2 = 0 then .inr (.inr (H, message W))
  else .inl (vector s a b u v)

variable [DecidableEq G]

/-- Exact algebraic meaning of both tested exceptions. -/
theorem factors (x : F) (ha : (compact s).TranscriptPair s a b)
    (hu : (holderCompact s).TranscriptPair s u v) (keyed : s.B = x • s.A) :
    (x + issuerExponent W) • s.A = W 1 • s.D ∧
    s.g0 + (H) • s.g + message W • s.g1 = W 2 • s.D := by
  obtain ⟨first, second, _⟩ := (represents s W).mp (pair_represents s a b ha)
  constructor
  · unfold issuerExponent
    rw [add_smul, neg_smul, ← keyed, first]
    abel
  · rw [← holder_unblinded s W u v hu]
    unfold holderPoint message
    rw [neg_smul]
    calc
      _ = (s.g0 + s.holderBlind) - W 3 • s.g1 - W 4 • s.g := by abel
      _ = _ := by rw [second]; abel

theorem tested (x : F) (ha : (compact s).TranscriptPair s a b)
    (hu : (holderCompact s).TranscriptPair s u v) (keyed : s.B = x • s.A) :
    (W 1 = 0 ↔ W 0 = x) ∧
    (W 2 = 0 ↔ s.g0 + (H) • s.g + message W • s.g1 = 0) := by
  obtain ⟨first, second⟩ := factors s a b u v x ha hu keyed
  obtain ⟨hA, hD⟩ := of_decide_eq_true ha.1
  unfold issuerExponent at first
  rw [← sub_eq_add_neg] at first
  constructor
  · constructor
    · intro z
      rw [z, zero_smul] at first
      exact (sub_eq_zero.mp ((smul_eq_zero.mp first).resolve_right hA)).symm
    · intro z
      rw [z, sub_self, zero_smul] at first
      exact (smul_eq_zero.mp first.symm).resolve_right hD
  · rw [second, smul_eq_zero, or_iff_left hD]

/-- A consumer can plug this core into any frame on the same one signed
coordinate. No predicate relation occurs in the reader or its proof. -/
theorem reader_sound [DecidableEq F] {Msg Out : Type} {P : ℕ}
    (X : Frame ((bases s issuerBase).scheme (F := F)) G Msg Out P) (o : Out)
    (pg : X.pg = s.pg) (points : X.commitments o = [s.C])
    (indices : X.indices o = [0]) (hidden : X.disclosed o = [])
    (x : F) (key : s.issuerPublic = x • issuerBase) (scope : X.pkOf o = s.issuerPublic)
    (ha : (compact s).TranscriptPair s a b)
    (hu : (holderCompact s).TranscriptPair s u v) (keyed : s.B = x • s.A) :
    X.BoundTo x o ∧ X.CoreHolds x o (reader s issuerBase a b u v) := by
  refine ⟨⟨scope.trans key, @Subsingleton.elim Unit _ (X.context o) ()⟩, ?_⟩
  obtain ⟨h₁,h₃⟩ := tested s a b u v x ha hu keyed
  unfold reader
  split
  next z => exact congrArg (fun y : F => y • issuerBase) (h₁.mp z)
  next nz =>
    split
    next z => exact h₃.mp z
    next nz' =>
      obtain ⟨op,cred,tag,h⟩ := combined s x a b ha u v hu keyed nz nz'
      have denom : x + issuerExponent W ≠ 0 := by
        unfold issuerExponent
        rw [← sub_eq_add_neg]
        exact sub_ne_zero.mpr (Ne.symm (mt h₁.mpr nz))
      unfold KeyedCredential at cred
      rw [h] at cred
      unfold Frame.CoreHolds
      rw [pg, points, indices, hidden]
      exact ⟨.cons op .nil, rfl, by simp, tag, denom, cred⟩

end Socket.Credential.BbsSharp
