-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Instance
import Mathlib.Data.Set.Card

/-!
# S.0 Multiplicities (definitions)

The sharper analysis of the star extractor replaces the number of proofs `m` in the loss and the
cost by a multiplicity `d ≤ m`. Nothing in `../star` changes: the setting, the extractor and `ε`
are imported.

* `HashMult S d`: at most `d` proofs can have any one hash input. Then `d ≤ m` always, and
  `d = 1` when distinct proofs never share a hash input.
* `PosMult T idx d`: the table form. For every position `j` and centre `c`, at most `d` proofs
  sit at `j` in some entry `T (update c j x)`. The set depends on `c` only off `j`.
* `AnnexData.RangeStmtEntryInj A`: the annex hypothesis for `d = 1`. Two range statements, of
  any outputs, are equal only for the same entry. The range statement carries the plugin index
  (RP-7), so this is a property of the encoding, alongside `hashIn_inj`.

Sets are counted with `Set.ncard`, so no decidability instance enters the statements.

Definitions only; no proofs.
-/

namespace Star

/-- **Hash-input multiplicity at most `d`**: for every hash input `h`, at most `d` proofs `i`
have `h` as their verifier's hash input, for some output `o`. -/
def HashMult {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
    (S : StarSetting m Stmt Proof Commit H Chal Out) (d : ℕ) : Prop :=
  ∀ h : H, {i : Fin m | ∃ o, S.hashOf i o = h}.ncard ≤ d

/-- **Position multiplicity at most `d`** of a table `T` with positions `idx`: for every position
`j` and centre `c`, at most `d` proofs `i` sit at position `j` in some entry `T (update c j x)`,
that is, in some rerun that changes only position `j`. -/
def PosMult {Chal α : Type} {P m' : ℕ} (T : (Fin P → Chal) → α)
    (idx : Fin m' → α → Option (Fin P)) (d : ℕ) : Prop :=
  ∀ (j : Fin P) (c : Fin P → Chal),
    {i : Fin m' | ∃ x, idx i (T (Function.update c j x)) = some j}.ncard ≤ d

/-- **Range statements carry their entry** (new hypothesis, for `d = 1` in the annex instance):
two range statements, of any outputs, are equal only for the same entry. The range statement
includes the plugin index, and RP-7 proves the range challenge input injective in it. -/
def AnnexData.RangeStmtEntryInj {k : ℕ} {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (e e' : Fin k) (o o' : Out), A.stmtR e o = A.stmtR e' o' → e = e'

end Star
