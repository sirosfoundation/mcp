-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Basic

/-!
# S0.1 The group-level vocabulary of the socket

The socket works over the scalar field `F` (`Z_r`) and the group `G` (G1) as an `F`-module, as
`lean/agm` does. This file names the objects that the contract and the assumption games share:

* `PedGens`, `Opens`: the commitment generators `(Y_0, Y_1)` (A.5.2.3) and "the commitment `D`
  opens to `(m, s)`", that is `D = m·Y_0 + s·Y_1`;
* `SigGens`, `Bm`, `SigEq`: the signature generators `P1, Q_1, H_1, …, H_L`, the point
  `B(m) = P1 + domain·Q_1 + Σ m_i·H_i`, and the signature equation of assumption a) as revised
  (review round 2, B2): `A ≠ 0` and `(x + e)·A = B(m)`, **with `e` possibly `0`**;
* `allGens`, `IsGenRel`: the generators as one list and an explicit nonzero relation among them
  (assumption b)'s "no relation among the generators … can be found").

Restated from `lean/agm` rather than imported (a lighter build): agm's `Bbs.Stmt` carries the
generators inside the statement and checks the pairing; here the generators are global
parameters and the issuer key enters as the scalar `x` (with `W = x·BP2` read through NP-9).
agm's `IsRelation` is over the prover's received elements; `IsGenRel` is over the fixed
generators only.

Definitions only; no proofs.
-/

namespace Socket

open scoped BigOperators

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- The commitment generators `(Y_0, Y_1)`: `Y_0` multiplies the message, `Y_1` the opening. -/
structure PedGens (G : Type) where
  Y0 : G
  Y1 : G

/-- `D` opens to `(m, s)`: `D = m·Y_0 + s·Y_1`. -/
def Opens (pg : PedGens G) (D : G) (ms : F × F) : Prop :=
  D = ms.1 • pg.Y0 + ms.2 • pg.Y1

/-- The signature generators of a credential with `L` messages: `P1`, `Q_1`, `H_1, …, H_L`. -/
structure SigGens (G : Type) (L : ℕ) where
  P1 : G
  Q1 : G
  H : Fin L → G

/-- `B(m) = P1 + domain·Q_1 + Σ_i m_i·H_i`. -/
def Bm {L : ℕ} (sg : SigGens G L) (dom : F) (m : Fin L → F) : G :=
  sg.P1 + dom • sg.Q1 + ∑ i, m i • sg.H i

/-- **The signature equation** (assumption a), revised form): `A ≠ 0` and `(x + e)·A = B(m)`;
`e = 0` is allowed. -/
def SigEq {L : ℕ} (sg : SigGens G L) (dom x : F) (m : Fin L → F) (A : G) (e : F) : Prop :=
  A ≠ 0 ∧ (x + e) • A = Bm sg dom m

/-- All generators, in a fixed order: `P1, Q_1, H_1, …, H_L, Y_0, Y_1`. -/
def allGens {L : ℕ} (sg : SigGens G L) (pg : PedGens G) : List G :=
  [sg.P1, sg.Q1] ++ List.ofFn sg.H ++ [pg.Y0, pg.Y1]

/-- An explicit relation among the generators: as many coefficients as generators, not all zero,
with `Σ v_i·g_i = 0`. -/
def IsGenRel (gens : List G) (v : List F) : Prop :=
  v.length = gens.length ∧ (∃ a ∈ v, a ≠ 0) ∧ (List.zipWith (· • ·) v gens).sum = 0

end Socket
