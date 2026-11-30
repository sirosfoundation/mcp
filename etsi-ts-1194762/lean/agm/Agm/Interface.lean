-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Basis
import Star.Setting

/-!
# B0.2 The algebraic extraction instance (one proof type) and the algebraic star setting

`AlgInst fs`, for a compact Fiat–Shamir proof system `fs` (`Star.CompactFS`, the same interface as
Theorem A) whose challenges are scalars, is what Theorem B needs from one proof type:

* `groups s t`: the G1 elements of the hash input `(s, t)` (statement and first message), in a
  fixed order; the prover explains exactly these when it queries the random oracle (condition C1);
* `Wit s` and `rel s π w`: the proof type's witnesses and its relation, in the group; pairings
  against fixed G2 elements may occur in `rel` and in `fs.checks` (Type 3);
* `ell` and `bad B s t E`: the bad challenges of one random-oracle query, a function of what is
  fixed before the challenge is drawn (the received elements `B`, the hash input, the explanations
  `E`), at most `ell` of them (Lemma L1);
* `extract B s t E π`: a witness, or an explicit relation among `B` (Lemma L2);
* `second s π w`: a second proof for a transcript pair (the StarPairs corollary).

The three soundness conditions are Props (`BadBound`, `ExtractSound`, `SecondSound`); an instance
proves them once (the generic linear form, `Agm/Linear.lean`, proves them for every proof type of
Maurer's linear form). `AlgStarSetting` attaches one instance to each of the `m` proofs of a
Theorem A `StarSetting` (reused unchanged) and records C1 for hash inputs (`groupsOf`); C2 is the
setting's `hashIn_inj`.

Definitions only; no proofs.
-/

namespace Agm

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]
variable {Stmt Proof Commit : Type}

/-- **An algebraic extraction instance** for one proof type `fs` (see the module docstring). -/
structure AlgInst (F G : Type) [Field F] [AddCommGroup G] [Module F G]
    (fs : CompactFS Stmt Proof Commit F) where
  /-- C1: the G1 elements of the hash input `(s, t)`, in a fixed order. -/
  groups : Stmt → Commit → List G
  /-- The witnesses of a statement. -/
  Wit : Stmt → Type
  /-- The relation, in the group, for statement `s` and the elements that proof `π` carries. -/
  rel : (s : Stmt) → Proof → Wit s → Prop
  /-- The bad-set bound per random-oracle query. -/
  ell : ℕ
  /-- The bad challenges of one query: received elements, hash input, explanations. -/
  bad : List G → Stmt → Commit → List (List F) → Finset F
  /-- Extraction: a witness, or an explicit relation among the received elements. -/
  extract : List G → (s : Stmt) → Commit → List (List F) → Proof → Wit s ⊕ List F
  /-- A second proof of `s` from an accepted proof and a witness (for transcript pairs). -/
  second : (s : Stmt) → Proof → Wit s → Proof

namespace AlgInst

variable {fs : CompactFS Stmt Proof Commit F}

/-- **Lemma L1 (per proof type)**: at most `ell` bad challenges per query. -/
def BadBound (I : AlgInst F G fs) : Prop :=
  ∀ B s t E, (I.bad B s t E).card ≤ I.ell

/-- **Lemma L2 (per proof type)**: if `E` explains `groups s t` over `B`, `π` passes every check
but the challenge equation, its first message is `t`, and its challenge is not bad, then
`extract` returns a witness of `rel s π`, or an explicit relation among `B`. -/
def ExtractSound (I : AlgInst F G fs) : Prop :=
  ∀ (B : List G) (s : Stmt) (t : Commit) (E : List (List F)) (π : Proof),
    ExplainsAll B E (I.groups s t) → fs.checks s π = true → fs.firstMsg s π = t →
    fs.chal s π ∉ I.bad B s t E →
    Sum.elim (fun w => I.rel s π w) (fun v => IsRelation B v) (I.extract B s t E π)

/-- Second proofs: a witness of `rel s π` and a proof `π` that passes every check but the
challenge equation give a transcript pair `(π, second s π w)` (Theorem A's `TranscriptPair`). -/
def SecondSound (I : AlgInst F G fs) : Prop :=
  ∀ (s : Stmt) (π : Proof) (w : I.Wit s),
    I.rel s π w → fs.checks s π = true → fs.TranscriptPair s π (I.second s π w)

/-- The three soundness conditions of an instance. -/
def Sound (I : AlgInst F G fs) : Prop := I.BadBound ∧ I.ExtractSound ∧ I.SecondSound

end AlgInst

/-- **The algebraic star setting**: a Theorem A `StarSetting` (unchanged) whose `m` proofs each
carry an algebraic extraction instance, with
- C1 for hash inputs: `groupsOf h` are the G1 elements of the hash input `h`, those of proof
  `i`'s instance on `hashIn i s t`;
- one bad set per hash input (`badOf`, at most `ell` elements: `BadBound`), containing the bad
  set of every proof that hashes that input (`bad_sub`). Distinct proof types hash distinct
  inputs (domain separation, MM-4), so a query is bad for at most one instance's bad set; proofs
  of one type that share a hash input share its bad set.

C2 (injective hash inputs) is `S.hashIn_inj`. -/
structure AlgStarSetting (F G : Type) [Field F] [AddCommGroup G] [Module F G] (m : ℕ)
    (Stmt Proof Commit : Fin m → Type) (H Out : Type) where
  /-- Theorem A's setting, with scalar challenges. -/
  S : StarSetting m Stmt Proof Commit H F Out
  /-- The instance of each proof. -/
  inst : (i : Fin m) → AlgInst F G (S.fs i)
  /-- C1: the G1 elements of a hash input. -/
  groupsOf : H → List G
  /-- C1 for the proofs' hash inputs. -/
  groupsOf_hashIn : ∀ i s t, groupsOf (S.hashIn i s t) = (inst i).groups s t
  /-- `ℓ_max`: the bad-set bound per random-oracle query. -/
  ell : ℕ
  /-- The bad challenges of one query at hash input `h`. -/
  badOf : List G → H → List (List F) → Finset F
  /-- Every proof's bad set at its hash input is inside the input's bad set. -/
  bad_sub : ∀ i B s t E, (inst i).bad B s t E ⊆ badOf B (S.hashIn i s t) E

/-- At most `ell` bad challenges per hash input. -/
def AlgStarSetting.BadBound {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type}
    (A : AlgStarSetting F G m Stmt Proof Commit H Out) : Prop :=
  ∀ B h E, (A.badOf B h E).card ≤ A.ell

end Agm
