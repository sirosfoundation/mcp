-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyBlocks

/-! The predicate provider's input has no signature, issuer, keyed test,
or signing log. Each installation must supply the actual view and evidence. -/

namespace Socket.Credential.Blocks
open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {P : ℕ}

structure Native (pg : PedGens G) (Stmt : Fin P → Type)
    (m : ∀ i, Meaning F G (Stmt i)) (Q R : Type) where
  view : Q → ∀ i, Stmt i
  read : Q → R → ∀ i, (m i).Result
  evidence : Q → R → Prop
  sound : ∀ q r, evidence q r → ∀ i, (m i).Holds pg (view q i) (read q r i)

variable {S : Fin P → Type} {m : ∀ i, Meaning F G (S i)}
  {Q R : Type} {pg : PedGens G}

/-- Independently checked local readers give one native joint certificate.
A directly certified reader need not be of this product form. -/
def fromMembers (view : Q → ∀ i, S i) (E : Fin P → Type)
    (read : ∀ i, Q → E i → (m i).Result)
    (ok : ∀ i, Q → E i → Prop)
    (checked : ∀ i q r, ok i q r → (m i).Holds pg (view q i) (read i q r)) :
    Native pg S m Q (∀ i, E i) where
  view := view
  read q r i := read i q (r i)
  evidence q r := ∀ i, ok i q (r i)
  sound q r h i := checked i q (r i) (h i)

variable {Msg Out : Type} {L : ℕ} {I : Scheme F L}

/-- Projection agreement is the installation obligation. The projected evidence
must come from the original packet and its replies in the host game. -/
def attach (X : Frame I G Msg Out P) (B : Native X.pg X.Statement X.meaning Q R)
    (project : Out → Q)
    (same : ∀ o i, B.view (project o) i = X.statement i o) : Family X R where
  read o := B.read (project o)
  evidence o := B.evidence (project o)
  sound := by
    intro o r h i
    rw [← same]
    exact B.sound _ r h i

variable {Stmt Proof Commit : Fin (P+1) → Type} {H Chal : Type}
    {V : StarSetting (P+1) Stmt Proof Commit H Chal Out} (X : Pair I G Msg V)

/-- The single-challenge credential adapter uses only the core fields of a
pair installation. Its public test includes the registered public key. -/
structure PairCore : Prop where
  domain : ∀ o, V.ok o = true → X.frame.context o = I.domain (X.frame.pkOf o)
  core : ∀ k o c, V.ok o = true → X.frame.pkOf o = I.pk k →
    CompatPair (V.fs 0) (X.slots 0) (V.stmt 0 o) (V.proof 0 o) c →
    X.frame.CoreHolds k o (X.core o c)

def pairCore (h : PairCore X) : Core X.frame (Proof 0) where
  read := X.core
  accepts k o := V.ok o = true ∧ X.frame.pkOf o = I.pk k
  evidence o c := CompatPair (V.fs 0) (X.slots 0) (V.stmt 0 o) (V.proof 0 o) c
  sound k o c g e := ⟨⟨g.2,h.domain o g.1⟩,h.core k o c g.1 g.2 e⟩

end Socket.Credential.Blocks
