-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Linear

/-!
# B0.7 The BBS presentation proof at the group level (Annex A CoreProofVerify)

The parsed BBS proof of Annex A clause A.5.6.5 with committed disclosures (A.5.7.4,
ProofVerifyInit), as a compact Fiat–Shamir proof system over G1 (`fs`), at the level of group
elements and scalars (the octet encodings, the challenge input and the presentation context stay
in the ACL2 model: CD-5, CD-6, CD-7, NP-4; they enter here only as C2):

- `Stmt`: the generators the verifier uses (`P1`, `Q_1`, `H`, `Y_0`, `Y_1`), `domain`, the disclosed
  scalars (`disclosed j = some m`), the committed indexes, the prover's points `Ā`, `B̄`, `D` and
  the commitments `C_b`, and the plain rest of the challenge input (`ctx`);
- `Proof`: `ê`, `r̂1`, `r̂3`, `m̂` (one per undisclosed index), `ŝ` (one per commitment), `c`;
- `firstMsg`: `T1 = B̄·c + Ā·ê + D·r̂1`, `T2 = Bv·c + D·r̂3 + Σ_k H_{u_k}·m̂_k`,
  `C̃_b = Y_0·m̂_{k_b} + Y_1·ŝ_b − C_b·c`, with `Bv = P1 + Q_1·domain + Σ_disclosed H_j·m_j`;
- `checks`: the shapes with CoreProofVerify's bound `L ≤ 2^64 − 2` and `valid_proof_tuple`'s
  `N ≤ 2^64 − 2` and `N ≤ U`; the committed indexes increasing and undisclosed; Ā, B̄, D and every
  `C_b` not the identity; the responses **and the challenge** nonzero (`valid_proof_tuple`:
  `disjoint(scalars, (0))`, with the challenge among the scalars; A.5.3.4.2); and the pairing
  check `e(Ā, W) = e(B̄, BP2)` (`PairingData`: Type 3, a bilinear map with a fixed G2 base point
  and issuer key).

Not modelled here (statement level, carried by the verifier's own data or by `ok`):
`valid_generators` (distinct, not the identity, not `P1`), the validity of `W`, the
disclosed-index bookkeeping (`valid_indexes`, `disjoint`), and `domain` as the hash of the public
key, the generators and the header.

Definitions only; no proofs.
-/

namespace Agm.Bbs

/-- The pairing data: a bilinear map `G1 × G2 → GT`, the G2 base point `BP2` and the issuer key
`W` (fixed G2 elements; modelling choice M2). Bilinearity is the type of `pair`; nondegeneracy,
when used, is a hypothesis (annex assumption b)). -/
structure PairingData (F G G2 GT : Type) [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup G2] [Module F G2] [AddCommGroup GT] [Module F GT] where
  pair : G →ₗ[F] G2 →ₗ[F] GT
  bp2 : G2
  W : G2

/-- The BBS statement at the group level (see the module docstring). -/
structure Stmt (F G Ctx : Type) where
  P1 : G
  Q1 : G
  H : List G
  Y0 : G
  Y1 : G
  domain : F
  disclosed : List (Option F)
  cidx : List ℕ
  Abar : G
  Bbar : G
  D : G
  C : List G
  ctx : Ctx
  deriving DecidableEq

/-- The BBS proof at the group level. -/
structure Proof (F : Type) where
  ehat : F
  r1hat : F
  r3hat : F
  mhat : List F
  shat : List F
  c : F
  deriving DecidableEq

/-- The first message the verifier recomputes: `T1`, `T2` and the `C̃_b`. -/
structure Commit (G : Type) where
  T1 : G
  T2 : G
  Ct : List G
  deriving DecidableEq

variable {F G Ctx : Type} [Field F] [AddCommGroup G] [Module F G]

/-- The undisclosed indexes, increasing. -/
def undisc (s : Stmt F G Ctx) : List ℕ :=
  (List.range s.disclosed.length).filter fun j => (s.disclosed.getD j none).isNone

/-- `Bv = P1 + Q_1·domain + Σ_{disclosed j} H_j·m_j`. -/
def Bv (s : Stmt F G Ctx) : G :=
  s.P1 + s.domain • s.Q1 + ((s.H.zip s.disclosed).map fun p => p.2.getD 0 • p.1).sum

/-- The position of the committed index `j` among the undisclosed indexes. -/
def posU (s : Stmt F G Ctx) (j : ℕ) : ℕ := (undisc s).idxOf j

/-- The verifier's first message (ProofVerifyInit). -/
def firstMsg (s : Stmt F G Ctx) (π : Proof F) : Commit G where
  T1 := π.c • s.Bbar + π.ehat • s.Abar + π.r1hat • s.D
  T2 := π.c • Bv s + π.r3hat • s.D + (((undisc s).zip π.mhat).map fun p => p.2 • s.H.getD p.1 0).sum
  Ct := (List.range s.C.length).map fun b =>
    π.mhat.getD (posU s (s.cidx.getD b 0)) 0 • s.Y0 + π.shat.getD b 0 • s.Y1 - π.c • s.C.getD b 0

variable {G2 GT : Type} [AddCommGroup G2] [Module F G2] [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT]

/-- Every check of CoreProofVerify except the challenge equation (see the module docstring). -/
def checks (pd : PairingData F G G2 GT) (s : Stmt F G Ctx) (π : Proof F) : Bool :=
  decide (s.H.length = s.disclosed.length ∧ s.H.length ≤ 2 ^ 64 - 2 ∧ s.C.length ≤ 2 ^ 64 - 2 ∧
    s.C.length ≤ (undisc s).length ∧ s.cidx.Pairwise (· < ·) ∧ π.c ≠ 0 ∧
    π.mhat.length = (undisc s).length ∧
    s.C.length = s.cidx.length ∧ π.shat.length = s.C.length ∧ (∀ j ∈ s.cidx, j ∈ undisc s) ∧
    s.Abar ≠ 0 ∧ s.Bbar ≠ 0 ∧ s.D ≠ 0 ∧ (∀ x ∈ s.C, x ≠ 0) ∧
    π.ehat ≠ 0 ∧ π.r1hat ≠ 0 ∧ π.r3hat ≠ 0 ∧ (∀ x ∈ π.mhat, x ≠ 0) ∧ (∀ x ∈ π.shat, x ≠ 0) ∧
    pd.pair s.Abar pd.W = pd.pair s.Bbar pd.bp2)

/-- **The BBS presentation proof** as a compact Fiat–Shamir proof system over G1. -/
def fs (pd : PairingData F G G2 GT) : Star.CompactFS (Stmt F G Ctx) (Proof F) (Commit G) F where
  checks := checks pd
  firstMsg := firstMsg
  chal _ π := π.c

end Agm.Bbs
