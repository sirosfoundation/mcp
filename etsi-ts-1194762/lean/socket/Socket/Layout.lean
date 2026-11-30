-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.S2Tree
import Socket.Honest

/-!
# T0.1 A layout's proofs: types, completeness, plugin soundness (draft, M3 statement round)

For a layout (`TreeLayout`, `Socket/Statements/S2Tree.lean`), per proof `lp`:
- `StmtT`, `ProofT`: its statement and proof types (`Stmt i`, `Proof i` for a pair proof at entry
  `i`; `A`, `Q` for a tree proof), and `stmtAt`, `proofAt`, read from an output;
- `Hin`: the hash inputs of a tree proof's rounds, `hin r s x` for the statement `s` and the
  transcript so far `x : Pre r` (`Unit` for a pair proof: its input is the star setting's
  `hashIn i`);
- `HashLink` (**new**, a matching statement): on accepted outputs, a tree proof's round-`r` entry
  hashes at `hin r` of its statement and transcript;
- `Covers` (**new**, structural): every entry is a pair proof's or a round of a tree proof;
- `TreeProverComplete` (**new** plugin hypothesis, as `ProverComplete`): a `μ`-round prover
  returns `none` with probability at most `δ`, and every returned proof passes `checks` and
  carries, at round `r`, the answer at `hin r` of its transcript, for every oracle function;
- `Complete`: `ProverComplete` for a pair proof, `TreeProverComplete` for a tree proof;
- `Ext`, `Sound`, `extAt`: a plugin's extractor in its slot's own form (from a second proof, or
  from a transcript tree), its soundness (`PairSound`, or `TreeSound` of `Socket/Slot/Tree.lean`),
  and its result for an output and its extraction witnesses (`LayoutProof.Wit`).

Definitions only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}

/-- The statement type of one proof. -/
def LayoutProof.StmtT (_S : StarSetting M Stmt Proof Commit H Chal Out) :
    LayoutProof M Chal Out → Type
  | .pair i _ => Stmt i
  | .tree _ _ _ A _ _ _ _ _ => A

/-- The proof type of one proof. -/
def LayoutProof.ProofT (_S : StarSetting M Stmt Proof Commit H Chal Out) :
    LayoutProof M Chal Out → Type
  | .pair i _ => Proof i
  | .tree _ _ _ _ Q _ _ _ _ => Q

/-- The statement of one proof in an output. -/
def LayoutProof.stmtAt (S : StarSetting M Stmt Proof Commit H Chal Out) :
    (lp : LayoutProof M Chal Out) → Out → lp.StmtT S
  | .pair i _, o => S.stmt i o
  | .tree _ _ _ _ _ _ _ stmtOf _, o => stmtOf o

/-- The proof of one proof in an output. -/
def LayoutProof.proofAt (S : StarSetting M Stmt Proof Commit H Chal Out) :
    (lp : LayoutProof M Chal Out) → Out → lp.ProofT S
  | .pair i _, o => S.proof i o
  | .tree _ _ _ _ _ _ _ _ proofOf, o => proofOf o

/-- The hash inputs of a tree proof's rounds (`Unit` for a pair proof). -/
def LayoutProof.Hin (H : Type) : LayoutProof M Chal Out → Type
  | .pair _ _ => Unit
  | .tree μ _ _ A _ Pre _ _ _ => (r : Fin μ) → A → Pre r → H

/-- **(new, matching statement)** On accepted outputs, a tree proof's round-`r` entry hashes at
`hin r` of its statement and transcript up to round `r`. -/
def LayoutProof.HashLink (S : StarSetting M Stmt Proof Commit H Chal Out) :
    (lp : LayoutProof M Chal Out) → lp.Hin H → Prop
  | .pair _ _, _ => True
  | .tree _ rnd _ _ _ _ tf stmtOf proofOf, hin => ∀ o, S.ok o = true → ∀ r,
      S.hashOf (rnd r) o = hin r (stmtOf o) (tf.pre r (stmtOf o) (proofOf o))

/-- Entry `i` is this proof's (a pair proof) or one of its rounds (a tree proof). -/
def LayoutProof.Covers (i : Fin M) : LayoutProof M Chal Out → Prop
  | .pair j _ => j = i
  | .tree _ rnd _ _ _ _ _ _ _ => ∃ r, rnd r = i

/-- **(new, structural)** Every entry of the star setting belongs to a proof of the layout. -/
def TreeLayout.Covers {n : ℕ} (Lay : TreeLayout M Chal Out n) : Prop :=
  ∀ i : Fin M, ∃ t, (Lay.proof t).Covers i

variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]

/-- **(new plugin hypothesis) Completeness of a `μ`-round prover** with abort bound `δ`, for every
oracle function: `none` has probability at most `δ`, and every returned proof passes `checks` and
carries at each round the answer at that round's hash input. -/
def TreeProverComplete {μ : ℕ} {A W Q : Type} {Pre : Fin μ → Type}
    (tf : TreeFS μ A Q Chal Pre) (hin : (r : Fin μ) → A → Pre r → H) (rel : A → W → Prop)
    (pr : Prover H Chal A W Q) (δ : ℝ≥0∞) : Prop :=
  ∀ s w, rel s w → ∀ f : H → Chal,
    Pr{let r ← simulateQ (fnImpl f) (pr s w)}[r = none] ≤ δ ∧
    ∀ π, some π ∈ support (simulateQ (fnImpl f) (pr s w)) →
      tf.checks s π = true ∧ ∀ r, tf.chal r s π = f (hin r s (tf.pre r s π))

/-- The completeness of one proof, in its slot's form. -/
def LayoutProof.Complete (S : StarSetting M Stmt Proof Commit H Chal Out) {W : Type} :
    (lp : LayoutProof M Chal Out) → lp.Hin H → (lp.StmtT S → W → Prop) →
      Prover H Chal (lp.StmtT S) W (lp.ProofT S) → ℝ≥0∞ → Prop
  | .pair i _, _, rel, pr, δ => ProverComplete (S.fs i) (S.hashIn i) rel pr δ
  | .tree _ _ _ _ _ _ tf _ _, hin, rel, pr, δ => TreeProverComplete tf hin rel pr δ

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- A plugin's extractor in its slot's form: from a second proof, or from a transcript tree. -/
def LayoutProof.Ext (S : StarSetting M Stmt Proof Commit H Chal Out) :
    (lp : LayoutProof M Chal Out) → Meaning F G (lp.StmtT S) → Type
  | .pair i _, Mn => Stmt i → Proof i → Proof i → Mn.Result
  | .tree μ _ ts A Q _ _ _ _, Mn => A → (((r : Fin μ) → Fin (ts.arity r)) → Q) → Mn.Result

/-- A plugin's soundness in its slot's form: `PairSound`, or `TreeSound`. -/
def LayoutProof.Sound (S : StarSetting M Stmt Proof Commit H Chal Out) (pg : PedGens G) :
    (lp : LayoutProof M Chal Out) → (Mn : Meaning F G (lp.StmtT S)) → lp.Ext S Mn → Prop
  | .pair i κ, Mn, ext => PairSound (S.fs i) κ Mn pg ext
  | .tree _ _ ts _ _ _ tf _ _, Mn, ext => TreeSound tf ts Mn pg ext

/-- A plugin's extraction result for output `o` and its extraction witnesses. -/
def LayoutProof.extAt (S : StarSetting M Stmt Proof Commit H Chal Out) :
    (lp : LayoutProof M Chal Out) → (Mn : Meaning F G (lp.StmtT S)) → lp.Ext S Mn → Out →
      lp.Wit S → Mn.Result
  | .pair i _, _, ext, o, π₂ => ext (S.stmt i o) (S.proof i o) π₂
  | .tree _ _ _ _ _ _ _ stmtOf _, _, ext, o, t => ext (stmtOf o) t

end Socket
