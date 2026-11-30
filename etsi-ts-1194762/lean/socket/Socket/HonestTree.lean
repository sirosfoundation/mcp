-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Honest

/-!
# T0.7 The honest presentation, one prover per proof (draft, M3 statement round)

`Honest S` (`Socket/Honest.lean`) has one prover per **entry** of the star setting, with the
entry's types. A tree plugin is **one** prover that fills `μ` entries. `HonestT n PStmt PProof`
is the same description with one prover per **proof** (`n` proofs with their own statement and
proof types `PStmt t`, `PProof t`), and no star setting: S3 and S3′ use none (they only run the
presentation); S1, which checks acceptance, links it to a layout
(`Socket/Statements/S1Tree.lean`).

`Honest.toT`: the frozen `Honest S` is the case of one proof per entry, field by field; its
presentation is the same program (`HonestT.present` is `Honest.present`, verbatim).

Definitions only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

/-- **The honest presentation with one prover per proof** (see the module docstring). -/
structure HonestT (n : ℕ) (PStmt PProof : Fin n → Type) (H Chal Out : Type) where
  Req : Type
  Cred : Type
  Opn : Type
  Pub : Type
  sampleOpn : Cred → ProbComp Opn
  pub : Req → Cred → Opn → Pub
  stmt : (t : Fin n) → Pub → PStmt t
  Wit : Fin n → Type
  wit : (t : Fin n) → Cred → Opn → Wit t
  rel : (t : Fin n) → PStmt t → Wit t → Prop
  prover : (t : Fin n) → Prover H Chal (PStmt t) (Wit t) (PProof t)
  assemble : Pub → ((t : Fin n) → PProof t) → Out

variable {n : ℕ} {PStmt PProof : Fin n → Type} {H Chal Out : Type}

/-- **The honest presentation** (as `Honest.present`). -/
def HonestT.present (h : HonestT n PStmt PProof H Chal Out) (req : h.Req) (cred : h.Cred) :
    OracleComp (unifSpec + (H →ₒ Chal)) (Option Out) := do
  let o ← liftComp (h.sampleOpn cred) (unifSpec + (H →ₒ Chal))
  let pb := h.pub req cred o
  let rs ← seqDep (β := fun t => Option (PProof t)) fun t =>
    h.prover t (h.stmt t pb) (h.wit t cred o)
  pure ((allSome rs).map (h.assemble pb))

/-- Every proof's relation holds for every fresh opening (as `Honest.Valid`). -/
def HonestT.Valid (h : HonestT n PStmt PProof H Chal Out) (req : h.Req) (cred : h.Cred) :
    Prop :=
  ∀ o ∈ support (h.sampleOpn cred), ∀ t, h.rel t (h.stmt t (h.pub req cred o)) (h.wit t cred o)

/-- The frozen `Honest S` as one prover per entry. -/
def Honest.toT {m : ℕ} {Stmt Proof Commit : Fin m → Type}
    {S : Star.StarSetting m Stmt Proof Commit H Chal Out} (h : Honest S) :
    HonestT m Stmt Proof H Chal Out :=
  ⟨h.Req, h.Cred, h.Opn, h.Pub, h.sampleOpn, h.pub, h.stmt, h.Wit, h.wit, h.rel, h.prover,
    h.assemble⟩

end Socket
