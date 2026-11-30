-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Group
import Socket.Oracle

/-!
# S0.7 The issuer and the games of assumptions a)–c)

In the soundness statements every assumption of A.9.3 enters as the success probability of a
**named reduction** in one of the games below, never as a hypothesis "the assumption holds".

**The issuer** (`Issuer`): key generation, the public key, the secret scalar `x`, the domain of a
public key (A.6.2.3, a scalar fixed by the key, the generators and the header), and a
**deterministic** signer on scalar vectors (BBS-15 derives `e` from the key and the messages).
`none` is the signer's refusal (`x + e = 0`).

**a), forgery half** (`forgeExp`): the adversary gets the public key and the signing oracle; it
wins with a solution `(m, A, e)` of the **signature equation** (`SigEq`, `e = 0` allowed; review
round 2, B2) for a vector `m` on which the oracle never returned a signature (a refusal, `none`,
signs nothing and is not logged, as in the unforgeability game). BBS-15's signer refuses only when
x + e(M) = 0, which happens with probability at most q_s/r for its deterministic e; a refusal signs
nothing. **a), key half** (`keyExp`): it wins when it outputs `x`. Both are chosen-message games
against the same signer.

**b)** (`relExp`): an explicit nonzero relation among the fixed generators
`P1, Q_1, H_1, …, H_L, Y_0, Y_1` (`IsGenRel`).

**c)** (`collExp`): a collision of a function, here the message map `enc` of A.6.1.2 (for `OCTETS`
messages, `hash_to_scalar`; MM-2). The function is fixed and unkeyed, so this is a named
reduction's success probability ("human ignorance"), not a bound over all adversaries.

Definitions only; no proofs.
-/

open OracleComp OracleSpec

namespace Socket

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- **The issuer** (see the module docstring). -/
structure Issuer (F G : Type) (L : ℕ) where
  /-- The key material. -/
  K : Type
  keyGen : ProbComp K
  /-- The public key. -/
  PK : Type
  pk : K → PK
  /-- The secret scalar `x` (with `W = x·BP2`). -/
  sk : K → F
  /-- The domain of a public key (with the fixed generators and header). -/
  dom : PK → F
  /-- The deterministic signer on scalar vectors; `none` is a refusal. -/
  sign : K → (Fin L → F) → Option (G × F)

/-- The signing oracle. -/
abbrev SignSpec (F G : Type) (L : ℕ) := ((Fin L → F) →ₒ Option (G × F))

variable {L : ℕ}

/-- The signing oracle of key `k`, logging the vectors on which it returned a signature; coins
pass through. -/
def signImpl (I : Issuer F G L) (k : I.K) :
    QueryImpl (unifSpec + SignSpec F G L) (StateT (List (Fin L → F)) ProbComp) :=
  fun t => match t with
    | .inl n => StateT.lift (liftM (unifSpec.query n))
    | .inr m => match I.sign k m with
      | some sig => do
          modify (m :: ·)
          pure (some sig)
      | none => pure none

open Classical in
/-- **Assumption a), forgery half**: a solution of the signature equation for a vector on which
the oracle never returned a signature. -/
noncomputable def forgeExp (I : Issuer F G L) (sg : SigGens G L)
    (R : I.PK → OracleComp (unifSpec + SignSpec F G L) ((Fin L → F) × G × F)) :
    ProbComp Bool := do
  let k ← I.keyGen
  let ((m, A, e), log) ← (simulateQ (signImpl I k) (R (I.pk k))).run []
  pure (decide (SigEq sg (I.dom (I.pk k)) (I.sk k) m A e ∧ m ∉ log))

/-- **Assumption a), key half**: the secret scalar, with the signing oracle. -/
noncomputable def keyExp [DecidableEq F] (I : Issuer F G L)
    (R : I.PK → OracleComp (unifSpec + SignSpec F G L) F) : ProbComp Bool := do
  let k ← I.keyGen
  let (x, _) ← (simulateQ (signImpl I k) (R (I.pk k))).run []
  pure (decide (x = I.sk k))

open Classical in
/-- **Assumption b)**: an explicit nonzero relation among the fixed generators. -/
noncomputable def relExp (gens : List G) (R : ProbComp (List F)) : ProbComp Bool := do
  let v ← R
  pure (decide (IsGenRel gens v))

/-- **Assumption c)**: a collision of the function `enc`. -/
def collExp {Msg : Type} [DecidableEq Msg] [DecidableEq F] (enc : Msg → F)
    (R : ProbComp (Msg × Msg)) : ProbComp Bool := do
  let (a, b) ← R
  pure (decide (a ≠ b ∧ enc a = enc b))

/-- The success probability of a game. -/
noncomputable abbrev adv (exp : ProbComp Bool) : ENNReal := Pr{let b ← exp}[b = true]

end Socket
