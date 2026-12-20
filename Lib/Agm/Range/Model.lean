-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Linear

/-!
# B0.9 The range proof at the group level (Annex A A.7.3.2–A.7.3.5)

The parsed range proof of `lo ≤ m ≤ hi` for the commitment `D` (the BBS commitment of the
attribute; the link is `Agm/Link.lean`), as a compact Fiat–Shamir proof system over G1 (`fs`):

- `Stmt`: `Y_0`, `Y_1`, `D`, `lo`, `hi` and the plain rest of the challenge input (`ctx`: plugin,
  index, attribute, params, `SHA256(env)`, nonce);
- `Proof`: the challenge `c` and, per digit `i`, `(D_i, z_{b,i}, z_{s,i}, z_{t,i})`;
- `firstMsg`: the digit commitments `D_i` (carried by the proof) and
  `A_i = Y_0·z_b + Y_1·z_s − D_i·c`, `B_i = D_i·(z_b − c) + Y_1·z_t` (range_proof_verify);
- `checks`: `0 ≤ lo < hi < 2^32`, one digit per base, and the sum check
  `Σ β_i·D_i = C′ = D − Y_0·lo` (A.7.3.2), with the bases `β` of `range_bases(hi − lo)`.

Definitions only; no proofs.
-/

namespace Agm.Range

/-- The range statement. -/
structure Stmt (G Ctx : Type) where
  Y0 : G
  Y1 : G
  D : G
  lo : ℕ
  hi : ℕ
  ctx : Ctx
  deriving DecidableEq

/-- The range proof: the challenge and, per digit, `(D_i, z_b, z_s, z_t)`. -/
structure Proof (F G : Type) where
  c : F
  digits : List (G × F × F × F)
  deriving DecidableEq

/-- The recomputed first message: the `D_i`, the `A_i` and the `B_i`. -/
structure Commit (G : Type) where
  Di : List G
  A : List G
  B : List G
  deriving DecidableEq

/-- `range_bases(n)` (A.7.3.2): `2^0, …, 2^(k−2)` and `n − 2^(k−1) + 1`, with `k` the bit length of
`n`. -/
def bases (n : ℕ) : List ℕ :=
  (List.range (Nat.size n - 1)).map (2 ^ ·) ++ [n - 2 ^ (Nat.size n - 1) + 1]

variable {F G Ctx : Type} [Field F] [AddCommGroup G] [Module F G]

/-- The number of digits `k` of a statement. -/
def nK (s : Stmt G Ctx) : ℕ := (bases (s.hi - s.lo)).length

/-- The verifier's first message (range_proof_verify). -/
def firstMsg (s : Stmt G Ctx) (π : Proof F G) : Commit G where
  Di := π.digits.map (·.1)
  A := π.digits.map fun d => d.2.1 • s.Y0 + d.2.2.1 • s.Y1 - π.c • d.1
  B := π.digits.map fun d => (d.2.1 - π.c) • d.1 + d.2.2.2 • s.Y1

variable [DecidableEq G]

/-- Every check of range_proof_verify except the challenge equation, with the instance's bounds
(see the module docstring). -/
def checks (s : Stmt G Ctx) (π : Proof F G) : Bool :=
  decide (s.lo < s.hi ∧ s.hi < 2 ^ 32 ∧ π.digits.length = nK s ∧
    (((bases (s.hi - s.lo)).zip π.digits).map fun p => (p.1 : F) • p.2.1).sum =
      s.D - (s.lo : F) • s.Y0)

/-- **The range proof** as a compact Fiat–Shamir proof system over G1. -/
def fs : Star.CompactFS (Stmt G Ctx) (Proof F G) (Commit G) F where
  checks := checks
  firstMsg := firstMsg
  chal _ π := π.c

end Agm.Range
