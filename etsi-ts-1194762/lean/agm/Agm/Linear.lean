-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Interface

/-!
# B0.3 Maurer's linear form: the generic algebraic extraction instance

Most proof types (the BBS presentation, the range proof, every G1 commitment opening) verify
`t = M z − c X` row by row: a matrix `M` of G1 elements (`base`), a target `X` (`target`), the
responses `z` (`resp`) and the challenge `c`, the challenge entering linearly. Entries of `M` and
`X` may be **prover-chosen** (Ā and D in the BBS proof, the digit commitments `D_i` in the range
proof). Some first-message elements are carried by the proof itself (the `D_i`: `carry`).

`LinForm fs` is that structure, with the explanation vectors of every entry computed from the
explanations `E` of `groups s t` (`baseRep`, `targetRep`, `rowRep`). `LinForm.toAlgInst`
is the generic instance with `ℓ = 1`:
- `bad`: the one challenge, if any, for which `T̂ + c·X̂` lies in the span of the explained
  columns while `X̂` does not (`InSpan`);
- `extract`: a solution `w` of `M̂ w = X̂` (a witness), or the nonzero residual of the
  representation-level verifier equation (an explicit relation);
- `second`: `z′ = z + (c′ − c)·w` at a challenge `c′ ≠ c` for which the new proof passes the
  checks.

The Props `Verifier`, `Respond`, `RowAssemble`, `RepSound` and `SecondExists` are what an
instance proves about its data; `linFormSoundStatement` (Lemma L1 and L2) turns them into
`AlgInst.Sound`.

Definitions only; no proofs.
-/

namespace Agm

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]
variable {Stmt Proof Commit : Type}

/-- **Maurer's linear form** of a proof type `fs` (see the module docstring). -/
structure LinForm (F G : Type) [Field F] [AddCommGroup G] [Module F G]
    (fs : CompactFS Stmt Proof Commit F) where
  /-- C1: the G1 elements of the hash input `(s, t)`, in a fixed order. -/
  groups : Stmt → Commit → List G
  /-- Rows (first-message components checked with the challenge) and columns (responses). -/
  rows : Stmt → ℕ
  cols : Stmt → ℕ
  /-- The G1 elements the proof carries into its first message (the range proof's `D_i`). -/
  carry : Stmt → Proof → List G
  /-- The matrix `M` and the target `X`, given the carried elements. -/
  base : (s : Stmt) → List G → Fin (rows s) → Fin (cols s) → G
  target : (s : Stmt) → List G → Fin (rows s) → G
  /-- The responses `z` of a proof. -/
  resp : (s : Stmt) → Proof → Fin (cols s) → F
  /-- The first message from the carried elements and the rows; and its rows. -/
  assemble : (s : Stmt) → List G → (Fin (rows s) → G) → Commit
  row : (s : Stmt) → Commit → Fin (rows s) → G
  /-- The proof with the same carried elements, challenge `c` and responses `z`. -/
  respond : (s : Stmt) → Proof → F → (Fin (cols s) → F) → Proof
  /-- Explanation vectors of `M`, `X` and the rows, from the explanations `E` of `groups s t`. -/
  baseRep : (s : Stmt) → List (List F) → Fin (rows s) → Fin (cols s) → ℕ → F
  targetRep : (s : Stmt) → List (List F) → Fin (rows s) → ℕ → F
  rowRep : (s : Stmt) → List (List F) → Fin (rows s) → ℕ → F

namespace LinForm

variable {fs : CompactFS Stmt Proof Commit F} (L : LinForm F G fs)

/-- The verifier in linear form: for a proof that passes the checks, the first message is
assembled from the carried elements and the rows `M z − c X`. -/
def Verifier : Prop :=
  ∀ s π, fs.checks s π = true → fs.firstMsg s π = L.assemble s (L.carry s π) fun j =>
    (∑ l, L.resp s π l • L.base s (L.carry s π) j l) - fs.chal s π • L.target s (L.carry s π) j

/-- For a proof that passes the checks, `respond` keeps the carried elements and sets the
challenge and the responses. -/
def Respond : Prop :=
  ∀ s π c z, fs.checks s π = true → L.carry s (L.respond s π c z) = L.carry s π ∧
    L.resp s (L.respond s π c z) = z ∧
    fs.chal s (L.respond s π c z) = c

/-- `row` reads back the rows of an assembled first message, which determines it. -/
def RowAssemble : Prop :=
  ∀ s gs v, L.row s (L.assemble s gs v) = v

/-- The explanation vectors are right: for a proof `π` that passes the checks and explanations
`E` of `groups s t` over `B`, with `t = firstMsg s π`, they evaluate to the entries of `M`, `X`
and the rows, and vanish beyond `B`. -/
def RepSound : Prop :=
  ∀ (B : List G) s π (E : List (List F)), fs.checks s π = true →
    ExplainsAll B E (L.groups s (fs.firstMsg s π)) →
    (∀ j l, evalV (L.baseRep s E j l) B = L.base s (L.carry s π) j l) ∧
    (∀ j, evalV (L.targetRep s E j) B = L.target s (L.carry s π) j) ∧
    (∀ j, evalV (L.rowRep s E j) B = L.row s (fs.firstMsg s π) j) ∧
    (∀ k, B.length ≤ k →
      (∀ j l, L.baseRep s E j l k = 0) ∧ (∀ j, L.targetRep s E j k = 0) ∧
        ∀ j, L.rowRep s E j k = 0)

/-- The relation in the group: `M w = X` for the elements `π` carries. -/
def Rel (s : Stmt) (π : Proof) (w : Fin (L.cols s) → F) : Prop :=
  ∀ j, (∑ l, w l • L.base s (L.carry s π) j l) = L.target s (L.carry s π) j

/-- A good second challenge exists: some `c′ ≠ c` at which `z + (c′ − c)·w` passes the checks
(e.g. no response is zero). -/
def SecondExists : Prop :=
  ∀ s π (w : Fin (L.cols s) → F), L.Rel s π w → fs.checks s π = true →
    ∃ c', c' ≠ fs.chal s π ∧
      fs.checks s (L.respond s π c' fun l => L.resp s π l + (c' - fs.chal s π) * w l) = true

/-- `v` lies in the span of the explained columns: `v j = Σ_l z_l • M̂_{j,l}` for some `z`. -/
def InSpan (s : Stmt) (E : List (List F)) (v : Fin (L.rows s) → ℕ → F) : Prop :=
  ∃ z : Fin (L.cols s) → F, ∀ j, (∑ l, z l • L.baseRep s E j l) = v j

open Classical in
/-- The bad challenge of one query (at most one): `T̂ + c·X̂` in the span while `X̂` is not. -/
noncomputable def bad (s : Stmt) (E : List (List F)) : Finset F :=
  if h : ∃ c, L.InSpan s E (fun j => L.rowRep s E j + c • L.targetRep s E j) ∧
      ¬ L.InSpan s E (L.targetRep s E) then {Classical.choose h} else ∅

/-- The residual of the representation-level verifier equation of row `j` for proof `π`. -/
def residual (s : Stmt) (E : List (List F)) (π : Proof) (j : Fin (L.rows s)) : ℕ → F :=
  L.rowRep s E j - ((∑ l, L.resp s π l • L.baseRep s E j l) - fs.chal s π • L.targetRep s E j)

open Classical in
/-- Extraction: a solution of `M̂ w = X̂`, or the first nonzero residual as a relation. -/
noncomputable def extract (B : List G) (s : Stmt) (E : List (List F)) (π : Proof) :
    (Fin (L.cols s) → F) ⊕ List F :=
  if h : L.InSpan s E (L.targetRep s E) then .inl (Classical.choose h)
  else if h' : ∃ j, L.residual s E π j ≠ 0 then
    .inr (toList (L.residual s E π (Classical.choose h')) B.length)
  else .inr []

open Classical in
/-- The second proof: `z + (c′ − c)·w` at a good `c′` (`SecondExists`); `π` itself if none. -/
noncomputable def second (s : Stmt) (π : Proof) (w : Fin (L.cols s) → F) : Proof :=
  if h : ∃ c', c' ≠ fs.chal s π ∧
      fs.checks s (L.respond s π c' fun l => L.resp s π l + (c' - fs.chal s π) * w l) = true
  then L.respond s π (Classical.choose h) fun l =>
    L.resp s π l + (Classical.choose h - fs.chal s π) * w l
  else π

/-- **The generic instance of a linear form**, with `ℓ = 1`. -/
noncomputable def toAlgInst : AlgInst F G fs where
  groups := L.groups
  Wit s := Fin (L.cols s) → F
  rel := L.Rel
  ell := 1
  bad _ s _ E := L.bad s E
  extract B s _ E π := L.extract B s E π
  second := L.second

end LinForm

end Agm
