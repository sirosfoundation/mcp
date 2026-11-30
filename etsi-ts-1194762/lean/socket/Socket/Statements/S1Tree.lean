-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Layout
import Socket.HonestTree

/-!
# T0.8 S1 for a mixed layout: statement (draft, M3 statement round)

The honest presentation for a layout `Lay` (`HonestL S Lay`): one prover per proof of the layout,
with its types (`LayoutProof.StmtT`, `ProofT`); a tree proof's prover makes its `μ` round
queries itself.

**(S1_T) `s1TreeStatement`** (top): for every oracle function `f`, an honest presentation of a
valid credential is accepted with probability at least `1 − Σ_t δ_t`, `δ_t` proof `t`'s stated
abort probability after its own retries.

Hypotheses:
- per proof, its completeness in its slot's form (`LayoutProof.Complete`: `ProverComplete`, or
  **new** `TreeProverComplete` with the rounds' hash inputs `hin t`);
- `AssembleOK` (EV-C, as `Honest.AssembleOK`, per proof of the layout);
- the layout: `Consistent` (of (XT)), **new** `HashLink` (a tree proof's round entries hash at
  `hin`), **new** `Covers` (every entry belongs to a proof);
- the credential is valid for the request.

For a layout of pair proofs, one per entry, this is (S1).

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {M n : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]

/-- The honest presentation for a layout: one prover per proof, with the proof's types. -/
abbrev HonestL (S : StarSetting M Stmt Proof Commit H Chal Out) (Lay : TreeLayout M Chal Out n) :=
  HonestT n (fun t => (Lay.proof t).StmtT S) (fun t => (Lay.proof t).ProofT S) H Chal Out

/-- An honestly assembled output passes `ok` and carries, for every proof of the layout, the
statement and the proof it was assembled from (EV-C). -/
def HonestL.AssembleOK {S : StarSetting M Stmt Proof Commit H Chal Out}
    {Lay : TreeLayout M Chal Out n} (h : HonestL S Lay) : Prop :=
  ∀ (req : h.Req) (cred : h.Cred) (o : h.Opn), o ∈ support (h.sampleOpn cred) →
    ∀ πs : (t : Fin n) → (Lay.proof t).ProofT S,
      S.ok (h.assemble (h.pub req cred o) πs) = true ∧
      ∀ t, (Lay.proof t).stmtAt S (h.assemble (h.pub req cred o) πs) =
          h.stmt t (h.pub req cred o) ∧
        (Lay.proof t).proofAt S (h.assemble (h.pub req cred o) πs) = πs t

/-- **(S1_T) Completeness for a mixed layout** (top; draft; see the module docstring). -/
def s1TreeStatement (S : StarSetting M Stmt Proof Commit H Chal Out)
    (Lay : TreeLayout M Chal Out n) (h : HonestL S Lay) (hin : (t : Fin n) → (Lay.proof t).Hin H)
    (δ : Fin n → ℝ≥0∞) : Prop :=
  Lay.Covers → (∀ t, (Lay.proof t).Consistent S) → (∀ t, (Lay.proof t).HashLink S (hin t)) →
  (∀ t, (Lay.proof t).Complete S (hin t) (h.rel t) (h.prover t) (δ t)) → h.AssembleOK →
  ∀ (req : h.Req) (cred : h.Cred), h.Valid req cred → ∀ f : H → Chal,
    1 - ∑ t, δ t ≤ Pr{let r ← simulateQ (fnImpl f) (h.present req cred)}[
      ∃ o, r = some o ∧ S.accepts o (fun i => f (S.hashOf i o)) = true]

end Socket
