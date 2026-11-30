-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Bbs.Lin
import Agm.Range.Lin

/-!
# B0.11 The shared-commitment link (Lemma L4, second half)

The link is a separate lemma over the witnesses that the two instances extract, not part of
Theorem B. A range proof of an attribute uses, as its `D`, the BBS commitment `C_b` at the
attribute's committed index `j = cidx[b]` (Annex A A.7.1.9, `CommittedView`; DR-TOP's tie
`D = commitments[position(c_idx, j)]`), with the same `Y_0`, `Y_1`.

* `pedersenBindingStatement`: two openings of one commitment `Y_0·m + Y_1·s` agree, or give the
  explicit nonzero relation `(m − m′)·Y_0 + (s − s′)·Y_1 = 0` (CD-3's form).
* `linkStatement` (**the link**): a BBS witness and a range witness for proofs that pass their
  checks, tied by `D = C_b`, give: the signed message `m_j` is `lo + v` with `v ≤ hi − lo`
  (`v = Range.vOf`), or the explicit nonzero relation `linkRel` between `Y_0` and `Y_1`, computed
  from the witnesses (usable by R1). With Lemma L3 (`bbsMeaningStatement`), `m_j` is the message
  at index `j` of the BBS signature that L3 extracts (DR-TOP (B) in straight-line form).

Definitions only; no proofs.
-/

namespace Agm

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Pedersen binding over G1 (CD-3's form), with an explicit relation: two openings of one
commitment agree, or `(m − m′)·Y_0 + (s − s′)·Y_1 = 0` with `m − m′ ≠ 0`. -/
def pedersenBindingStatement : Prop :=
  ∀ (Y0 Y1 D : G) (m s m' s' : F), D = m • Y0 + s • Y1 → D = m' • Y0 + s' • Y1 →
    m = m' ∨ (m - m' ≠ 0 ∧ (m - m') • Y0 + (s - s') • Y1 = 0)

variable {G2 GT CtxB CtxR : Type} [AddCommGroup G2] [Module F G2] [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT]

/-- The explicit relation of the link: the range proof's `bitRel` if a digit is not a bit, else
the difference of the two openings of `D = C_b`. -/
def linkRel (sB : Bbs.Stmt F G CtxB) (wB : Fin (Bbs.cols sB) → F) (sR : Range.Stmt G CtxR)
    (wR : Fin (Range.cols sR) → F) (b : ℕ) : F × F :=
  match Range.bitRel sR wR with
  | some p => p
  | none => ((Bbs.msgs sB wB).getD (sB.cidx.getD b 0) 0 - ((sR.lo + Range.vOf sR wR : ℕ) : F),
      Bbs.sOpen sB wB b - Range.svOf sR wR)

/-- **The shared-commitment link** (see the module docstring), with the values computed from the
two witnesses: the signed `m_j` is `lo + v` with `v ≤ hi − lo`, or `linkRel` is an explicit
nonzero relation between `Y_0` and `Y_1`. The ties `D = C_b`, the same `Y_0` and `Y_1`, are
hypotheses (DR-TOP's tie, EV-3′). -/
def linkStatement (pd : Bbs.PairingData F G G2 GT) : Prop :=
  ∀ (sB : Bbs.Stmt F G CtxB) (πB : Bbs.Proof F) (wB : Fin (Bbs.cols sB) → F)
    (sR : Range.Stmt G CtxR) (πR : Range.Proof F G) (wR : Fin (Range.cols sR) → F) (b : ℕ),
    (Bbs.fs pd).checks sB πB = true → (Bbs.lin pd).Rel sB πB wB →
    (Range.fs (F := F)).checks sR πR = true → Range.lin.Rel sR πR wR →
    b < Bbs.nC sB → sR.D = sB.C.getD b 0 → sR.Y0 = sB.Y0 → sR.Y1 = sB.Y1 →
    (Range.vOf sR wR ≤ sR.hi - sR.lo ∧
        (Bbs.msgs sB wB).getD (sB.cidx.getD b 0) 0 = ((sR.lo + Range.vOf sR wR : ℕ) : F)) ∨
      ((linkRel sB wB sR wR b).1 ≠ 0 ∧
        (linkRel sB wB sR wR b).1 • sB.Y0 + (linkRel sB wB sR wR b).2 • sB.Y1 = 0)

end Agm
