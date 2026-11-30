-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.UnforgeTree

/-!
# T0.11 Tree extraction, S2_T and U_T for one-round trees (option (c))

The full (XT) for multi-round trees is held (option (a)). For layouts whose tree proofs have
**exactly one round** (`OneRound`: `μ = 1`, a `k`-special-sound one-round plugin; a pair proof
always), the three statements are the frozen ones with this one extra hypothesis, unchanged
otherwise:
- **(XT₁) `xtOneRoundStatement`**: (XT). At `μ = 1`, `κ_t = (k_t − 1)·ell_t/N` and `K_t = k_t`: the
  loss is `(q + M)·Σ_t (k_t − 1)·ell_t/N` and the cost `1 + (q + M)·ℓ·Σ_t (k_t − 1)`;
- **(S2_T₁) `s2TreeOneRoundStatement`**: (S2_T);
- **(U_T₁) `unforgeTreeOneRoundStatement`**: (U_T).

What they lose against the full forms: multi-round tree plugins (`μ ≥ 2`, for example Bulletproofs).
A tree proof with no round (`μ = 0`) is excluded too: it has no entry, so acceptance says nothing
about its `checks` (for it the full (XT) fails: `κ = 0` while its transcript tree may not exist).

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

section xt

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}

/-- A tree proof has exactly one round (a pair proof: always). -/
def LayoutProof.OneRound : LayoutProof M Chal Out → Prop
  | .pair _ _ => True
  | .tree μ _ _ _ _ _ _ _ _ => μ = 1

variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(XT₁) Tree extraction for one-round trees.** -/
def xtOneRoundStatement {n : ℕ} (S : StarSetting M Stmt Proof Commit H Chal Out)
    (Lay : TreeLayout M Chal Out n) (ℓ : ℕ) : Prop :=
  (∀ t, (Lay.proof t).OneRound) → treeExtractionStatement S Lay ℓ

end xt

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(S2_T₁) The joint extraction for one-round trees.** -/
def s2TreeOneRoundStatement (X : LayoutSocket F G L P S I) (ℓ : ℕ) : Prop :=
  (∀ t, (X.layout.proof t).OneRound) → s2TreeStatement X ℓ

/-- **(U_T₁) Unforgeability with one-round tree plugins.** -/
def unforgeTreeOneRoundStatement {Msg Nonce : Type} [SampleableType Nonce] [Fintype Nonce]
    [DecidableEq Msg] [Inhabited Msg] [DecidableEq F] (X : LayoutSocket F G L P S I)
    (enc : Msg → F) (issOK : (Fin L → Msg) → Prop) (binds : (i : Fin M) → Stmt i → Nonce → Prop)
    (ν : Fin M → ℕ) (disclosed : Out → List (Fin L × Msg)) (ℓ : ℕ) : Prop :=
  (∀ t, (X.layout.proof t).OneRound) → unforgeTreeStatement X enc issOK binds ν disclosed ℓ

end Socket
