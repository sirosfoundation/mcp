-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Annex
import Agm.RelDL

/-!
# B0.13 The honest annex environment (hash-to-curve and an honest issuer)

The environment of the annex game (modelling choices M3 and M4; **annex assumptions c)** for
`hash_to_curve_g1` and for the hash that derives `e`, and **d)**, the honest issuer):
- `h2c l`: hash-to-curve at a label. Each new label gets the next fresh challenge element, which
  joins the prover's received elements; a repeated label adds nothing (receipts merged by label).
- `issue msgs`: the honest issuer signs the scalar message vector `msgs` with key `x`:
  `A = (x + e)⁻¹·B(msgs)` with `B(m) = P1 + Q_1·domain + Σ H_j·m_j` (CoreSign), and `e` uniform per
  distinct message vector (BBS-15 derives `e` by hashing the key and the messages: a random oracle
  keyed by `x`). `A` joins the received elements; a repeated vector returns the same `e` and adds
  nothing; `x + e = 0` returns `none` (CoreSign's INVALID).
- `coins n`: private coins.

`honestEnv ip x n0 nh` is this environment as an `ExplEnv` over `n0 + nh` challenge elements `t`:
the generators are `t 0, …, t (n0 − 1)`, the hash-to-curve answers the next `nh`; each element
comes with its row over `t` (a unit vector, or `(x + e)⁻¹·B(msgs)`'s rows for `A`);
`honestEnvFaithfulStatement` says the rows are right (R1's hypothesis).

Definitions only; no proofs.
-/

namespace Agm.Bbs

open OracleComp OracleSpec

/-- Environment requests of the annex game. -/
inductive EReq (F Lbl : Type) where
  | h2c (l : Lbl)
  | issue (msgs : List F)
  | coins (n : ℕ)

/-- Plain replies of the environment. -/
def ERep {F Lbl : Type} : EReq F Lbl → Type
  | .h2c _ => Unit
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
generators, and `domain`. -/
structure IssuerParams (F : Type) where
  iP1 : ℕ
  iQ1 : ℕ
  iH : List ℕ
  domain : F

/-- Well-formed issuer parameters: `P1`, `Q_1` and the `H_j` at distinct positions among the
`n0` generators. -/
def IssuerParams.WF {F : Type} (ip : IssuerParams F) (n0 : ℕ) : Prop :=
  (ip.iP1 :: ip.iQ1 :: ip.iH).Nodup ∧ ∀ k ∈ ip.iP1 :: ip.iQ1 :: ip.iH, k < n0

variable {F G Lbl : Type} [Field F] [AddCommGroup G] [Module F G]

/-- `B(msgs)` from values `gv k` at the generator positions (group elements or rows). -/
def issuerB {α : Type} [AddCommGroup α] [Module F α] (ip : IssuerParams F) (gv : ℕ → α)
    (msgs : List F) : α :=
  gv ip.iP1 + ip.domain • gv ip.iQ1 + ((ip.iH.zip msgs).map fun p => p.2 • gv p.1).sum

/-- The `k`-th challenge element (`0` beyond the budget) and its unit row. -/
def tAt {n : ℕ} (t : Fin n → G) (k : ℕ) : G := if h : k < n then t ⟨k, h⟩ else 0
def unitRow {n : ℕ} (k : ℕ) : Fin n → F := fun i => if i.val = k then 1 else 0

/-- The honest environment's state: issued `e` per message vector, used labels, next slot. -/
structure HState (F Lbl : Type) where
  eCache : List F → Option F
  h2c : Lbl → Bool
  slot : ℕ

variable [DecidableEq F] [DecidableEq Lbl] [SampleableType F]

/-- **The honest annex environment** with rows (see the module docstring). -/
noncomputable def honestEnv (ip : IssuerParams F) (x : F) (n0 nh : ℕ) :
    ExplEnv F G (EReq F Lbl) (Fin (n0 + nh)) ERep where
  σ := HState F Lbl
  init := pure ⟨fun _ => none, fun _ => false, n0⟩
  step t r := by
    cases r with
    | h2c l => exact fun st =>
        if st.h2c l then pure (((), []), st)
        else pure (((), [(tAt t st.slot, unitRow st.slot)]),
          { st with h2c := Function.update st.h2c l true, slot := st.slot + 1 })
    | issue msgs => exact fun st => match st.eCache msgs with
        | some e => pure ((if x + e = 0 then none else some e, []), st)
        | none => do
            let e ← $ᵗ F
            let st' := { st with eCache := Function.update st.eCache msgs (some e) }
            if x + e = 0 then pure ((none, []), st')
            else pure ((some e, [((x + e)⁻¹ • issuerB ip (tAt t) msgs,
              (x + e)⁻¹ • issuerB ip (fun k => (unitRow k : Fin (n0 + nh) → F)) msgs)]), st')
    | coins n => exact fun st => do
        let v ← $ᵗ (Fin (n + 1))
        pure ((v, []), st)
  gens t := (List.range n0).map fun k => (tAt t k, unitRow k)

/-- The honest environment's rows are right (the hypothesis `Faithful` of R1). -/
def honestEnvFaithfulStatement (ip : IssuerParams F) (x : F) (n0 nh : ℕ) : Prop :=
  (honestEnv (G := G) (Lbl := Lbl) ip x n0 nh).Faithful

end Agm.Bbs
