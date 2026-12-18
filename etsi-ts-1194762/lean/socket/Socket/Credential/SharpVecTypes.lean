-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.BbsSharpReader

/-! Public inputs for a keyed vector credential. One validity challenge
covers all responses, including the openings and the revealed projection.
The layout is an ordered selection. Unused hidden coordinates are allowed. -/

namespace Socket.Credential.SharpVec

open Star

structure Bases (G : Type) (L : ℕ) where
  issuerBase : G
  holderBase : G
  constantPoint : G
  attributeBase : Fin L → G
  pg : PedGens G

structure Layout (L N D : ℕ) where
  pos : Fin N → Fin L
  unique : (List.ofFn pos).Nodup
  rev : Fin D → Fin L
  distinct : (List.ofFn rev).Nodup
  disjoint : (List.ofFn rev).Disjoint (List.ofFn pos)

structure Points (G : Type) (N : ℕ) where
  A : G
  B : G
  D : G
  blinded : G
  commitments : Fin N → G

structure Statement (F G : Type) (L N D : ℕ) where
  bases : Bases G L
  issuer : G
  layout : Layout L N D
  points : Points G N
  disclosed : Fin D → F

/-- In order, the credential exponent, the first randomizer, inverse
second randomizer, holder shift, signed vector, and commitment coins. -/
abbrev Secrets (F : Type) (L N : ℕ) :=
  F × F × F × F × (Fin L → F) × (Fin N → F)

abbrev Image (F G : Type) (N D : ℕ) :=
  G × G × (Fin D → F) × (Fin N → G)

structure Proof (F : Type) (L N : ℕ) where
  challenge : F
  response : Secrets F L N

variable {F G : Type} {L N D : ℕ} [Field F] [AddCommGroup G] [Module F G]

def sum (b : Bases G L) (m : Fin L → F) : G :=
  ∑ j, m j • b.attributeBase j

def signedPoint (b : Bases G L) (h : G) (m : Fin L → F) : G :=
  b.constantPoint + h + sum b m

def commits (b : Bases G L) (u : Layout L N D) (m : Fin L → F) (rho : Fin N → F) :
    Fin N → G :=
  fun i => m (u.pos i) • b.pg.Y0 + rho i • b.pg.Y1

def honestProof (z mask : Secrets F L N) (c : F) : Proof F L N :=
  ⟨c, mask + c • z⟩

end Socket.Credential.SharpVec
