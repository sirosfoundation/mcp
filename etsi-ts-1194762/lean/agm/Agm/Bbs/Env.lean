-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Annex
import Agm.RelDL

/-!
# B0.13 The honest annex environment (hash-to-curve and an honest issuer)

The environment of the annex game (modelling choices M3 and M4; **annex assumptions c)** for
`hash_to_curve_g1` and for the hash that derives `e`, and **d)**, the honest issuer). The
received elements start with the G1 base point `g` (BP1, position `0`), then the `n0` honest
generators (positions `1, …, n0`), then the elements of the replies, in order.
- `h2c l`: hash-to-curve at a label; the reply is the **position** of the answer. The labels of
  the `n0` generators (`genLbl`) are registered: they return the generator's position and add
  nothing (hash_to_curve is deterministic). Each new label gets the next fresh challenge element,
  which joins the received elements; a repeated label returns its first position.
- `issue msgs`: the honest issuer signs the scalar message vector `msgs` with key `x`:
  `A = (x + e)⁻¹·B(msgs)` with `B(m) = P1 + Q_1·domain + Σ H_j·m_j` (CoreSign), and `e` uniform
  per distinct message vector (BBS-15 derives `e` by hashing the key and the messages: a random
  oracle keyed by `x`). `A` joins the received elements; a repeated vector returns the same `e`
  and adds nothing; `x + e = 0` returns `none` (CoreSign's INVALID). Unlike CoreSign, `x` and `e`
  range over all of `F`, any scalar vector is signed, and `B(m) = 0` is signed too (PLAN §4, M4).
- `coins n`: private coins.

`honestEnv ip x n0 nh genLbl` is this environment as an `ExplEnv` over `g` and `n0 + nh`
challenge elements `t`: the generators are `t 0, …, t (n0 − 1)`, the hash-to-curve answers the
next `nh`; each element comes with its row (a unit vector, or `(x + e)⁻¹·B(msgs)`'s rows for
`A`); `honestEnvFaithfulStatement` says the rows are right (R1's hypothesis).

Definitions only; no proofs.
-/

namespace Agm.Bbs

open OracleComp OracleSpec

/-- Environment requests of the annex game. -/
inductive EReq (F Lbl : Type) where
  | h2c (l : Lbl)
  | issue (msgs : List F)
  | coins (n : ℕ)

/-- Plain replies of the environment: the position of a hash-to-curve answer, the issued `e`. -/
def ERep {F Lbl : Type} : EReq F Lbl → Type
  | .h2c _ => ℕ
  | .issue _ => Option F
  | .coins n => Fin (n + 1)

/-- Issuance requests (counted by the issuance bound `q_s`). -/
def isIssueReq {F Lbl H : Type} : Req H (EReq F Lbl) → Bool
  | .env (.issue _) => true
  | _ => false

/-- Hash-to-curve requests (counted by the hash-to-curve budget `nh`). -/
def isH2cReq {F Lbl H : Type} : Req H (EReq F Lbl) → Bool
  | .env (.h2c _) => true
  | _ => false

/-- The issuer's public parameters: the positions of `P1`, `Q_1` and the `H_j` among the
received elements, and `domain`. -/
structure IssuerParams (F : Type) where
  iP1 : ℕ
  iQ1 : ℕ
  iH : List ℕ
  domain : F

/-- Well-formed issuer parameters: `P1`, `Q_1` and the `H_j` at distinct positions among the
`n0` generators (positions `1, …, n0`; position `0` is BP1). -/
def IssuerParams.WF {F : Type} (ip : IssuerParams F) (n0 : ℕ) : Prop :=
  (ip.iP1 :: ip.iQ1 :: ip.iH).Nodup ∧ ∀ k ∈ ip.iP1 :: ip.iQ1 :: ip.iH, 1 ≤ k ∧ k ≤ n0

variable {F G Lbl : Type} [Field F] [AddCommGroup G] [Module F G]

/-- `B(msgs)` from values `gv k` at the positions of the received elements (elements or rows). -/
def issuerB {α : Type} [AddCommGroup α] [Module F α] (ip : IssuerParams F) (gv : ℕ → α)
    (msgs : List F) : α :=
  gv ip.iP1 + ip.domain • gv ip.iQ1 + ((ip.iH.zip msgs).map fun p => p.2 • gv p.1).sum

/-- The `k`-th challenge element (`0` beyond the budget). -/
def tAt {n : ℕ} (t : Fin n → G) (k : ℕ) : G := if h : k < n then t ⟨k, h⟩ else 0

/-- The unit row of challenge slot `k`, and that of `g`. -/
def unitRow {n : ℕ} (k : ℕ) : Option (Fin n) → F
  | some i => if i.val = k then 1 else 0
  | none => 0
def gRow {n : ℕ} : Option (Fin n) → F
  | some _ => 0
  | none => 1

/-- The element and the row at position `k` of the initial received elements (`g`, then the
generators). -/
def genVal (g : G) {n : ℕ} (t : Fin n → G) (k : ℕ) : G := if k = 0 then g else tAt t (k - 1)
def genRow {n : ℕ} (k : ℕ) : Option (Fin n) → F := if k = 0 then gRow else unitRow (k - 1)

/-- The position of a generator's label (`k`-th label: position `k + 1`), if it is one. -/
def genPos [DecidableEq Lbl] (genLbl : List Lbl) (n0 : ℕ) (l : Lbl) : Option ℕ :=
  match genLbl.findIdx? (· == l) with
  | some k => if k < n0 then some (k + 1) else none
  | none => none

/-- The honest environment's state: issued `e` per message vector, label positions, the next
challenge slot, the number of elements added, and the issued `(position, e)` (a ghost record for
R2's proof, as in the reduction's `RState`; no reply reads it). -/
structure HState (F Lbl : Type) where
  eCache : List F → Option F
  h2c : Lbl → Option ℕ
  slot : ℕ
  count : ℕ
  issued : List (ℕ × F)

variable [DecidableEq F] [DecidableEq Lbl] [SampleableType F]

/-- **The honest annex environment** with rows (see the module docstring). -/
noncomputable def honestEnv (ip : IssuerParams F) (x : F) (n0 nh : ℕ) (genLbl : List Lbl) :
    ExplEnv F G (EReq F Lbl) (Fin (n0 + nh)) ERep where
  σ := HState F Lbl
  init := pure ⟨fun _ => none, genPos genLbl n0, n0, 0, []⟩
  step g t r := by
    cases r with
    | h2c l => exact fun st => match st.h2c l with
        | some k => pure ((k, []), st)
        | none =>
            let k := 1 + n0 + st.count
            pure ((k, [(tAt t st.slot, unitRow st.slot)]), ⟨st.eCache,
              Function.update st.h2c l (some k), st.slot + 1, st.count + 1, st.issued⟩)
    | issue msgs => exact fun st => match st.eCache msgs with
        | some e => pure ((if x + e = 0 then none else some e, []), st)
        | none => do
            let e ← $ᵗ F
            let st' : HState F Lbl := ⟨Function.update st.eCache msgs (some e), st.h2c,
              st.slot, st.count, st.issued⟩
            if x + e = 0 then pure ((none, []), st')
            else pure ((some e, [((x + e)⁻¹ • issuerB ip (genVal g t) msgs,
              (x + e)⁻¹ • issuerB ip (fun k => (genRow k : Option (Fin (n0 + nh)) → F)) msgs)]),
              (⟨st'.eCache, st'.h2c, st'.slot, st'.count + 1,
                st'.issued ++ [(1 + n0 + st'.count, e)]⟩ : HState F Lbl))
    | coins n => exact fun st => do
        let v ← $ᵗ (Fin (n + 1))
        pure ((v, []), st)
  gens g t := (g, gRow) :: (List.range n0).map fun k => (tAt t k, unitRow k)

/-- The honest environment's rows are right (the hypothesis `Faithful` of R1). -/
def honestEnvFaithfulStatement (ip : IssuerParams F) (x : F) (n0 nh : ℕ)
    (genLbl : List Lbl) : Prop :=
  (honestEnv (G := G) ip x n0 nh genLbl).Faithful

end Agm.Bbs
