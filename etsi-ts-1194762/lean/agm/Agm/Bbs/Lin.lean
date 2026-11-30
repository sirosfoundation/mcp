-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Bbs.Model
import Agm.Statements

/-!
# B0.8 The BBS presentation as a linear form; Lemma L3 (the BBS signature)

`lin pd` writes the BBS verifier in Maurer's form (`LinForm`), rows `T1`, `T2`, `C̃_b`; columns
`ê`, `r̂1`, `r̂3`, the `m̂_k` and the `ŝ_b`:

| row | `M` (prover-chosen: Ā, D) | `X` |
|---|---|---|
| `T1` | `Ā` at `ê`, `D` at `r̂1` | `−B̄` |
| `T2` | `D` at `r̂3`, `H_{u_k}` at `m̂_k` | `−Bv` |
| `C̃_b` | `Y_0` at `m̂_{k_b}`, `Y_1` at `ŝ_b` | `C_b` |

The G1 elements of the hash input (C1, `groups`), in this order: `P1, Q_1, Y_0, Y_1, Ā, B̄, D`,
the `H_j`, the `C_b`, `T1`, `T2`, the `C̃_b`. A witness `w` (`M w = X`) means
`e = w₀`, `r1 = −w₁`, `r3 = −w₂`, `m_{u_k} = w_{3+k}`, `s_b = w_{3+U+b}` (`wE`, `wR1`, `wR3`,
`msgs`, `sOpen`).

* `bbsLinFormStatement pd`: the five conditions of `linFormSoundStatement` hold for `lin pd`
  (the last when `N ≥ 2^66`, more than `cols + 3` under the checks' bounds: the second challenge
  avoids `c`, `0` and one root per response), so `inst pd` is a sound instance with `ℓ = 1`.
* `bbsMeaningStatement pd` (**Lemma L3**): with `W = x·BP2` and a nondegenerate pairing, a
  witness of an accepted-except-challenge proof opens every commitment to the signed message at
  its index, and gives CD-10's alternatives: (i) `(A, e)` with `A = (r3/r1)·Ā ≠ 0` and
  `(x + e)·A = B(m)` (a BBS signature on `m`), or (ii) `x = −e` (issuer-key recovery), or
  (iii) `B(m) = P1 + Q_1·domain + Σ H_j·m_j = 0` (a relation among the generators).

Definitions only; no proofs.
-/

namespace Agm.Bbs

variable {F G Ctx : Type} [Field F] [AddCommGroup G] [Module F G]

/-- C1: the G1 elements of the hash input, in a fixed order (see the module docstring). -/
def groups (s : Stmt F G Ctx) (t : Commit G) : List G :=
  [s.P1, s.Q1, s.Y0, s.Y1, s.Abar, s.Bbar, s.D] ++ s.H ++ s.C ++ [t.T1, t.T2] ++ t.Ct

/-- Sizes: messages `L`, undisclosed `U`, commitments `N`; rows `2 + N`, columns `3 + U + N`. -/
def nL (s : Stmt F G Ctx) : ℕ := s.H.length
def nU (s : Stmt F G Ctx) : ℕ := (undisc s).length
def nC (s : Stmt F G Ctx) : ℕ := s.C.length
def rows (s : Stmt F G Ctx) : ℕ := 2 + nC s
def cols (s : Stmt F G Ctx) : ℕ := 3 + nU s + nC s

/-- The entry of `M` at row `j` and column `l`, from the values `a` of `Ā, D, Y_0, Y_1` and `h k`
of `H_{u_k}` (used for the group elements and for their explanations alike). -/
def entry {α : Type} [Zero α] (s : Stmt F G Ctx) (abar d y0 y1 : α) (h : ℕ → α) (j l : ℕ) : α :=
  if j = 0 then (if l = 0 then abar else if l = 1 then d else 0)
  else if j = 1 then (if l = 2 then d else if 3 ≤ l ∧ l < 3 + nU s then h (l - 3) else 0)
  else if l = 3 + posU s (s.cidx.getD (j - 2) 0) then y0
  else if l = 3 + nU s + (j - 2) then y1 else 0

/-- The entry of `X` at row `j`, from the values of `B̄`, `Bv` and `C_b`. -/
def tentry {α : Type} [Neg α] (bbar bv : α) (c : ℕ → α) (j : ℕ) : α :=
  if j = 0 then -bbar else if j = 1 then -bv else c (j - 2)

variable {G2 GT : Type} [AddCommGroup G2] [Module F G2] [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT]

/-- **The BBS proof in Maurer's linear form.** -/
def lin (pd : PairingData F G G2 GT) : LinForm F G (fs (Ctx := Ctx) pd) where
  groups := groups
  rows := rows
  cols := cols
  carry _ _ := []
  base s _ j l :=
    entry s s.Abar s.D s.Y0 s.Y1 (fun k => s.H.getD ((undisc s).getD k 0) 0) j.val l.val
  target s _ j := tentry s.Bbar (Bv s) (fun b => s.C.getD b 0) j.val
  resp s π l :=
    if l.val = 0 then π.ehat else if l.val = 1 then π.r1hat else if l.val = 2 then π.r3hat
    else if l.val < 3 + nU s then π.mhat.getD (l.val - 3) 0 else π.shat.getD (l.val - 3 - nU s) 0
  assemble s _ v := ⟨getF v 0, getF v 1, (List.range (nC s)).map fun b => getF v (2 + b)⟩
  row _ t j := if j.val = 0 then t.T1 else if j.val = 1 then t.T2 else t.Ct.getD (j.val - 2) 0
  respond s _ c z := ⟨getF z 0, getF z 1, getF z 2, (List.range (nU s)).map fun k => getF z (3 + k),
    (List.range (nC s)).map fun b => getF z (3 + nU s + b), c⟩
  baseRep s E j l := entry s (eAt E 4) (eAt E 6) (eAt E 2) (eAt E 3)
    (fun k => eAt E (7 + (undisc s).getD k 0)) j.val l.val
  targetRep s E j := tentry (eAt E 5)
    (eAt E 0 + s.domain • eAt E 1 +
      ((List.range (nL s)).map fun i => (s.disclosed.getD i none).getD 0 • eAt E (7 + i)).sum)
    (fun b => eAt E (7 + nL s + b)) j.val
  rowRep s E j :=
    if j.val = 0 then eAt E (7 + nL s + nC s) else if j.val = 1 then eAt E (8 + nL s + nC s)
    else eAt E (9 + nL s + nC s + (j.val - 2))

/-- The BBS algebraic extraction instance (`ℓ = 1`). -/
noncomputable def inst (pd : PairingData F G G2 GT) : AlgInst F G (fs (Ctx := Ctx) pd) :=
  (lin pd).toAlgInst

/-- The instance conditions for the BBS proof (Lemma L1–L2 for BBS, through
`linFormSoundStatement`). -/
def bbsLinFormStatement [Fintype F] (pd : PairingData F G G2 GT) : Prop :=
  (lin (Ctx := Ctx) pd).Verifier ∧ (lin (Ctx := Ctx) pd).Respond ∧
    (lin (Ctx := Ctx) pd).RowAssemble ∧ (lin (Ctx := Ctx) pd).RepSound ∧
    (2 ^ 66 ≤ Fintype.card F → (lin (Ctx := Ctx) pd).SecondExists)

/-- The meaning of a witness: `e`, `r1`, `r3`, the full message vector `m` (disclosed scalars at
disclosed indexes), the commitment openings `s_b`. -/
def wE (s : Stmt F G Ctx) (w : Fin (cols s) → F) : F := getF w 0
def wR1 (s : Stmt F G Ctx) (w : Fin (cols s) → F) : F := -getF w 1
def wR3 (s : Stmt F G Ctx) (w : Fin (cols s) → F) : F := -getF w 2
def msgs (s : Stmt F G Ctx) (w : Fin (cols s) → F) : List F :=
  (List.range (nL s)).map fun j => (s.disclosed.getD j none).getD (getF w (3 + posU s j))
def sOpen (s : Stmt F G Ctx) (w : Fin (cols s) → F) (b : ℕ) : F := getF w (3 + nU s + b)

/-- `B(m) = P1 + Q_1·domain + Σ_j H_j·m_j` (CoreVerify's `B`). -/
def Bm (s : Stmt F G Ctx) (mf : List F) : G :=
  s.P1 + s.domain • s.Q1 + ((s.H.zip mf).map fun p => p.2 • p.1).sum

/-- The signature point `A = (r3/r1)·Ā`. -/
def sigA (s : Stmt F G Ctx) (w : Fin (cols s) → F) : G := (wR3 s w / wR1 s w) • s.Abar

/-- **Lemma L3 (the BBS signature)**: see the module docstring. The pairing hypothesis is the
nondegeneracy of `e(·, BP2)`; `W = x·BP2` is the honest issuer key (annex assumption b), d)). -/
def bbsMeaningStatement (pd : PairingData F G G2 GT) : Prop :=
  ∀ (x : F) (s : Stmt F G Ctx) (π : Proof F) (w : Fin (cols s) → F),
    pd.W = x • pd.bp2 → (∀ a : G, pd.pair a pd.bp2 = 0 → a = 0) →
    (fs pd).checks s π = true → (lin pd).Rel s π w →
    (∀ b < nC s, s.C.getD b 0 =
      (msgs s w).getD (s.cidx.getD b 0) 0 • s.Y0 + sOpen s w b • s.Y1) ∧
    ((sigA s w ≠ 0 ∧ (x + wE s w) • sigA s w = Bm s (msgs s w)) ∨ x = -wE s w ∨
      Bm s (msgs s w) = 0)

end Agm.Bbs
