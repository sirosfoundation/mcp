-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Range.Model
import Agm.Statements

/-!
# B0.10 The range proof as a linear form; Lemma L4 (bits and range)

`lin` writes range_proof_verify in Maurer's form: for each digit `i` (of `k`), row `A_i` with
`Y_0` at `z_{b,i}` and `Y_1` at `z_{s,i}`, target `D_i`; row `B_i` with **`D_i` (prover-chosen)** at
`z_{b,i}` and `Y_1` at `z_{t,i}`, target `D_i`. The `D_i` are carried by the proof. A witness `w`
means `b_i = w_{3i}`, `s_i = w_{3i+1}`, `t_i = w_{3i+2}` (`bit`, `opening`). The bit relation is
quadratic in the witness, but linear given the explained `D_i`, so the generic `ℓ = 1` applies. At
the representation level, `M̂ w = X̂` forces `b_i(1 − b_i) = 0` when the explanations of `Y_0` and
`Y_1` are independent; otherwise their dependence is itself an explicit relation.

The G1 elements of the hash input (C1, `groups`): `Y_0, Y_1, D`, the `D_i`, the `A_i`, the `B_i`.

* `rangeLinFormStatement`: the five conditions of `linFormSoundStatement` hold for `lin` (the last
  when `N ≥ 2^7`; the range checks constrain neither the responses nor the challenge, so any
  `c′ ≠ c` works and `N ≥ 2` would suffice), so `inst` is a sound instance with `ℓ = 1`.
* `rangeMeaningStatement` (**Lemma L4**): a witness of an accepted-except-challenge proof has every
  `b_i ∈ {0, 1}` and `D = Y_0·(lo + v) + Y_1·s′` with `v = Σ β_i b_i ≤ hi − lo` (no wraparound)
  and `s′ = Σ β_i s_i`, or gives the explicit nonzero relation `bitRel` between `Y_0` and `Y_1`
  (RP-4's alternatives, with the values computed from the witness).

Definitions only; no proofs.
-/

namespace Agm.Range

variable {F G Ctx : Type} [Field F] [AddCommGroup G] [Module F G]

/-- C1: the G1 elements of the hash input, in a fixed order. -/
def groups (s : Stmt G Ctx) (t : Commit G) : List G := [s.Y0, s.Y1, s.D] ++ t.Di ++ t.A ++ t.B

/-- Rows `2k`, columns `3k`. -/
def rows (s : Stmt G Ctx) : ℕ := 2 * nK s
def cols (s : Stmt G Ctx) : ℕ := 3 * nK s

/-- The entry of `M` at row `j`, column `l`, from the values of `Y_0`, `Y_1` and the `D_i`. -/
def entry {α : Type} [Zero α] (k : ℕ) (y0 y1 : α) (di : ℕ → α) (j l : ℕ) : α :=
  if j < k then (if l = 3 * j then y0 else if l = 3 * j + 1 then y1 else 0)
  else if l = 3 * (j - k) then di (j - k) else if l = 3 * (j - k) + 2 then y1 else 0

variable [DecidableEq G]

/-- **The range proof in Maurer's linear form.** -/
def lin : LinForm F G (fs (F := F) (G := G) (Ctx := Ctx)) where
  groups := groups
  rows := rows
  cols := cols
  carry _ π := π.digits.map (·.1)
  base s ds j l := entry (nK s) s.Y0 s.Y1 (fun i => ds.getD i 0) j.val l.val
  target s ds j := ds.getD (if j.val < nK s then j.val else j.val - nK s) 0
  resp _ π l :=
    let d := π.digits.getD (l.val / 3) (0, 0, 0, 0)
    if l.val % 3 = 0 then d.2.1 else if l.val % 3 = 1 then d.2.2.1 else d.2.2.2
  assemble s ds v := ⟨ds, (List.range (nK s)).map (getF v),
    (List.range (nK s)).map fun i => getF v (nK s + i)⟩
  row s t j := if j.val < nK s then t.A.getD j.val 0 else t.B.getD (j.val - nK s) 0
  respond _ π c z := ⟨c, π.digits.mapIdx fun i d =>
    (d.1, getF z (3 * i), getF z (3 * i + 1), getF z (3 * i + 2))⟩
  baseRep s E j l := entry (nK s) (eAt E 0) (eAt E 1) (fun i => eAt E (3 + i)) j.val l.val
  targetRep s E j := eAt E (3 + (if j.val < nK s then j.val else j.val - nK s))
  rowRep s E j :=
    if j.val < nK s then eAt E (3 + nK s + j.val) else eAt E (3 + 2 * nK s + (j.val - nK s))

/-- The range algebraic extraction instance (`ℓ = 1`). -/
noncomputable def inst : AlgInst F G (fs (F := F) (G := G) (Ctx := Ctx)) := lin.toAlgInst

/-- The instance conditions for the range proof (Lemma L1–L2 for the range proof). -/
def rangeLinFormStatement [Fintype F] : Prop :=
  (lin (F := F) (G := G) (Ctx := Ctx)).Verifier ∧ (lin (F := F) (G := G) (Ctx := Ctx)).Respond ∧
    (lin (F := F) (G := G) (Ctx := Ctx)).RowAssemble ∧
    (lin (F := F) (G := G) (Ctx := Ctx)).RepSound ∧
    (2 ^ 7 ≤ Fintype.card F → (lin (F := F) (G := G) (Ctx := Ctx)).SecondExists)

/-- The digit `b_i`, the opening `s_i` and `t_i` of a witness. -/
def bit (s : Stmt G Ctx) (w : Fin (cols s) → F) (i : ℕ) : F := getF w (3 * i)
def opening (s : Stmt G Ctx) (w : Fin (cols s) → F) (i : ℕ) : F := getF w (3 * i + 1)
def tOpen (s : Stmt G Ctx) (w : Fin (cols s) → F) (i : ℕ) : F := getF w (3 * i + 2)

variable [DecidableEq F]

/-- The value `v = Σ_i β_i·[b_i = 1]` (a natural number) and the opening `s′ = Σ_i β_i·s_i`. -/
def vOf (s : Stmt G Ctx) (w : Fin (cols s) → F) : ℕ :=
  ((List.range (nK s)).map fun i => if bit s w i = 1 then (bases (s.hi - s.lo)).getD i 0 else 0).sum
def svOf (s : Stmt G Ctx) (w : Fin (cols s) → F) : F :=
  ((List.range (nK s)).map fun i => ((bases (s.hi - s.lo)).getD i 0 : F) * opening s w i).sum

/-- The explicit relation of the first digit that is not a bit: `(b(1 − b), −(t − (1 − b)s))`,
with `b(1 − b)·Y_0 + (−(t − (1 − b)s))·Y_1 = 0`. -/
def bitRel (s : Stmt G Ctx) (w : Fin (cols s) → F) : Option (F × F) :=
  (List.range (nK s)).findSome? fun i =>
    let b := bit s w i
    if b * (1 - b) ≠ 0 then some (b * (1 - b), -(tOpen s w i - (1 - b) * opening s w i)) else none

/-- **Lemma L4 (bits and range)**, with the values computed from the witness: either every digit
is a bit, `v ≤ hi − lo` and `D = Y_0·(lo + v) + Y_1·s′`, or `bitRel` is an explicit nonzero
relation `a·Y_0 + c·Y_1 = 0` (`a ≠ 0`), which R1 bounds. -/
def rangeMeaningStatement : Prop :=
  ∀ (s : Stmt G Ctx) (π : Proof F G) (w : Fin (cols s) → F),
    (fs (F := F)).checks s π = true → lin.Rel s π w →
    ((∀ i < nK s, bit s w i = 0 ∨ bit s w i = 1) ∧ vOf s w ≤ s.hi - s.lo ∧
      s.D = ((s.lo + vOf s w : ℕ) : F) • s.Y0 + svOf s w • s.Y1) ∨
    ∃ a c, bitRel s w = some (a, c) ∧ a ≠ 0 ∧ a • s.Y0 + c • s.Y1 = 0

end Agm.Range
