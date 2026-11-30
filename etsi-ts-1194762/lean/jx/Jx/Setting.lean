-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

/-!
# 0.1 Setting: two compact Fiat–Shamir proofs of one prover output

The joint-extraction statement (A3b, `ASSUMPTIONS.md` of the ETSI proofs) is about two
Fiat–Shamir proofs carried by one prover output `o` (one presentation and one plugin entry `p`):

* `B`, the BBS proof of credential `k` (ProofVerify, A.5.5.5; CD-10's model `cd10/extract.lisp`);
* `R`, the range proof of entry `p` (range_proof_verify, A.7.3.4; RP-4's model
  `a7/range/model.lisp`).

Each is a *compact* proof: it carries its challenge, and the verifier recomputes the first message
from the statement and the proof (`CompactFS.firstMsg`), runs every check except the challenge
equation (`CompactFS.checks`), and compares the proof's challenge (`CompactFS.chal`) with the hash
of (statement, first message). The ACL2 hypothesis `a3b-transcript-pairs-p`
(`a7/envelope/verifier.lisp`) asks for a transcript pair of each proof, relative to the statements
of one presentation; `A3bPairs` is that hypothesis on the abstract setting. DR-TOP's other
hypotheses on the presentation (acceptance by verify_presentation, the conditions on entry `p`)
are `Setting.ok` together with the two challenge equations (`Setting.accepts`).

Definitions only; no proofs.
-/

namespace Jx

/-- A Fiat–Shamir proof system in compact form.

* `checks s π`: every check of the verifier except the challenge equation;
* `firstMsg s π`: the first message the verifier recomputes from the statement and the proof;
* `chal s π`: the challenge the proof carries (read by the verifier's parser, which may depend on
  the statement: the range proof is parsed with `k = Length(range_bases(n))` digits).

The verifier accepts `π` for `s` exactly when `checks s π` holds and `chal s π` is the hash of
`(s, firstMsg s π)` (`accepts`). -/
structure CompactFS (Stmt Proof Commit Chal : Type) where
  /-- Every check of the verifier except the challenge equation. -/
  checks : Stmt → Proof → Bool
  /-- The first message the verifier recomputes from the statement and the proof. -/
  firstMsg : Stmt → Proof → Commit
  /-- The challenge carried by the proof, as the verifier's parser reads it. -/
  chal : Stmt → Proof → Chal

namespace CompactFS

variable {Stmt Proof Commit Chal : Type} (fs : CompactFS Stmt Proof Commit Chal)

/-- The verifier's decision on `π` for `s` when the hash of `(s, fs.firstMsg s π)` is `ω`. -/
def accepts [DecidableEq Chal] (s : Stmt) (π : Proof) (ω : Chal) : Bool :=
  fs.checks s π && decide (fs.chal s π = ω)

/-- A special-soundness transcript pair for statement `s` (CD-10's and RP-4's hypotheses): both
proofs pass every check except the challenge equation for `s`, they have the same recomputed
first message, and their challenges differ. -/
def TranscriptPair (s : Stmt) (π₁ π₂ : Proof) : Prop :=
  fs.checks s π₁ = true ∧ fs.checks s π₂ = true ∧
    fs.firstMsg s π₁ = fs.firstMsg s π₂ ∧ fs.chal s π₁ ≠ fs.chal s π₂

end CompactFS

/-- The input of the one random oracle, tagged: `B` hash inputs on the left, `R` hash inputs on
the right. (The two challenge hashes of the text use distinct DSTs; one random oracle on tagged
inputs is the same as two independent random oracles.) -/
abbrev HashIn (StmtB CommitB StmtR CommitR : Type) : Type :=
  (StmtB × CommitB) ⊕ (StmtR × CommitR)

/-- The two proof systems and how a prover output `o` carries their statements and proofs: `B`
is proved by `proofB o` for `stmtB o`, `R` by `proofR o` for `stmtR o`. Both statements are
projections of the same `o`, so they share whatever `o` determines (the commitment `D` of the
range statement is a commitment of the BBS statement). -/
structure Setting (StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type) where
  /-- The BBS proof system (ProofVerify, compact form). -/
  fsB : CompactFS StmtB ProofB CommitB Chal
  /-- The range proof system (range_proof_verify, compact form). -/
  fsR : CompactFS StmtR ProofR CommitR Chal
  /-- The BBS statement of an output. -/
  stmtB : Out → StmtB
  /-- The BBS proof of an output. -/
  proofB : Out → ProofB
  /-- The range statement of an output. -/
  stmtR : Out → StmtR
  /-- The range proof of an output. -/
  proofR : Out → ProofR
  /-- The rest of the verifier's acceptance of an output: every check except the `B` and `R`
  challenge equations. (Instantiation: every other check of verify_presentation, including the
  other proofs of the presentation, verified by the wrapped prover against the same oracle and
  recorded in `o`, and the conditions on entry `p` that DR-TOP assumes.) -/
  ok : Out → Bool

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

namespace Setting

variable (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)

/-- The verifier's `B` hash input for output `o`: its statement and recomputed first message. -/
def hashB (o : Out) : HashIn StmtB CommitB StmtR CommitR :=
  .inl (S.stmtB o, S.fsB.firstMsg (S.stmtB o) (S.proofB o))

/-- The verifier's `R` hash input for output `o`: its statement and recomputed first message. -/
def hashR (o : Out) : HashIn StmtB CommitB StmtR CommitR :=
  .inr (S.stmtR o, S.fsR.firstMsg (S.stmtR o) (S.proofR o))

/-- Joint acceptance of `o` when the hashes of its `B` and `R` inputs are `ωB` and `ωR`: the
rest of the acceptance (`ok`) holds and both verifiers accept. -/
def accepts [DecidableEq Chal] (o : Out) (ωB ωR : Chal) : Bool :=
  S.ok o && S.fsB.accepts (S.stmtB o) (S.proofB o) ωB && S.fsR.accepts (S.stmtR o) (S.proofR o) ωR

end Setting

/-- **A3b's transcript pairs** (`a3b-transcript-pairs-p`, on the abstract setting): for the
statements of the one output `o`, a `B` transcript pair `(b₁, b₂)` for `stmtB o` (CD-10's
hypotheses) and an `R` transcript pair `(r₁, r₂)` for `stmtR o` (RP-4's hypotheses). -/
def A3bPairs (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) (o : Out)
    (b₁ b₂ : ProofB) (r₁ r₂ : ProofR) : Prop :=
  S.fsB.TranscriptPair (S.stmtB o) b₁ b₂ ∧ S.fsR.TranscriptPair (S.stmtR o) r₁ r₂

end Jx
