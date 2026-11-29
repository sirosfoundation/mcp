-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Nat.Notation

/-!
# 0.1 Setting: `m` compact Fiat–Shamir proofs of one prover output

The star extractor (B3) is about `m = 1 + k` Fiat–Shamir proofs carried by one prover output `o`:
in the annex instance (`Star/Instance.lean`), one BBS proof and `k` range proofs of one
presentation. All `m` verifiers hash into one random oracle with input type `H`.

`CompactFS` is copied unchanged from Jx (`Jx/Setting.lean`, branch `main`): a compact proof
carries its challenge, and the verifier recomputes the first message from the statement and the
proof (`firstMsg`), runs every check except the challenge equation (`checks`), and compares the
proof's challenge (`chal`) with the hash of (statement, first message).

`StarPairs` generalizes Jx's `A3bPairs`: a transcript pair for every one of the `m` proofs of the
one output `o`, each pair's first proof being `o`'s own proof.

Definitions only; no proofs.
-/

namespace Star

/-- A Fiat–Shamir proof system in compact form (copied unchanged from Jx).

* `checks s π`: every check of the verifier except the challenge equation;
* `firstMsg s π`: the first message the verifier recomputes from the statement and the proof;
* `chal s π`: the challenge the proof carries (read by the verifier's parser, which may depend on
  the statement). -/
structure CompactFS (Stmt Proof Commit Chal : Type) where
  /-- Every check of the verifier except the challenge equation. -/
  checks : Stmt → Proof → Bool
  /-- The first message the verifier recomputes from the statement and the proof. -/
  firstMsg : Stmt → Proof → Commit
  /-- The challenge carried by the proof, as the verifier's parser reads it. -/
  chal : Stmt → Proof → Chal

namespace CompactFS

variable {Stmt Proof Commit Chal : Type} (fs : CompactFS Stmt Proof Commit Chal)

/-- The verifier's decision on `π` for `s` when the hash of `(s, fs.firstMsg s π)` is `ω`. -/
def accepts [DecidableEq Chal] (s : Stmt) (π : Proof) (ω : Chal) : Bool :=
  fs.checks s π && decide (fs.chal s π = ω)

/-- A special-soundness transcript pair for statement `s`: both proofs pass every check except
the challenge equation, they have the same recomputed first message, and their challenges
differ. -/
def TranscriptPair (s : Stmt) (π₁ π₂ : Proof) : Prop :=
  fs.checks s π₁ = true ∧ fs.checks s π₂ = true ∧
    fs.firstMsg s π₁ = fs.firstMsg s π₂ ∧ fs.chal s π₁ ≠ fs.chal s π₂

end CompactFS

/-- `m` proof systems over one random oracle with input type `H`.
- Proof `i` of output `o` is `proof i o`, for statement `stmt i o`. Its verifier hashes
  `hashIn i (stmt i o) (firstMsg …)`.
- `hashIn_inj`: injective for each `i`. Two different proofs may share a hash input, e.g. two
  range proofs with the same DST and statement.
- Annex instance: `H` is the tagged `HashIn` (as in Jx), with proof 0 on the BBS side and proofs
  `1..k` on the range side. Injectivity holds by construction: this is Jx's modelling step, not a
  new assumption. -/
structure StarSetting (m : ℕ) (Stmt Proof Commit : Fin m → Type) (H Chal Out : Type) where
  /-- The proof systems. -/
  fs : (i : Fin m) → CompactFS (Stmt i) (Proof i) (Commit i) Chal
  /-- The statement of proof `i` of an output. -/
  stmt : (i : Fin m) → Out → Stmt i
  /-- Proof `i` of an output. -/
  proof : (i : Fin m) → Out → Proof i
  /-- The hash input of proof `i`'s verifier: its statement and first message. -/
  hashIn : (i : Fin m) → Stmt i → Commit i → H
  /-- For each `i`, the hash input determines the statement and the first message. -/
  hashIn_inj : ∀ i s c s' c', hashIn i s c = hashIn i s' c' → s = s' ∧ c = c'
  /-- The rest of the acceptance: every check of verify_presentation except the m challenge
  equations, exactly as Jx's `Setting.ok`. -/
  ok : Out → Bool

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

namespace StarSetting

variable (S : StarSetting m Stmt Proof Commit H Chal Out)

/-- The verifier's hash input for proof `i` of `o`. -/
def hashOf (i : Fin m) (o : Out) : H :=
  S.hashIn i (S.stmt i o) ((S.fs i).firstMsg (S.stmt i o) (S.proof i o))

/-- Acceptance of `o` when the hash of proof `i`'s input is `ω i`. -/
def accepts [DecidableEq Chal] (o : Out) (ω : Fin m → Chal) : Bool :=
  S.ok o && (List.finRange m).all fun i => (S.fs i).accepts (S.stmt i o) (S.proof i o) (ω i)

end StarSetting

/-- **The star pairs**, generalizing `A3bPairs`: for every proof `i` of the one output `o`, a
transcript pair `(proof i o, π₂ i)` for `stmt i o`. -/
def StarPairs (S : StarSetting m Stmt Proof Commit H Chal Out) (o : Out)
    (π₂ : (i : Fin m) → Proof i) : Prop :=
  ∀ i, (S.fs i).TranscriptPair (S.stmt i o) (S.proof i o) (π₂ i)

end Star
