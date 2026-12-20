-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Setting

/-!
# 0.6 The annex instance: one BBS proof and `k` range proofs (definitions)

`annexSetting A`, for `A : AnnexData k …`, is the `StarSetting (k + 1)` of one BBS proof
(credential `k₀`, proof `0`) and `k` range proofs (proofs `1, …, k`). As in Jx, it is abstract
over the statement, proof and first-message types of the two proof systems (`StmtB`, `ProofB`,
`CommitB`, `StmtR`, `ProofR`, `CommitR`), the challenge type and the output type: no concrete
instance is built.

Scope:
- Presentations whose plugin entries are all date-range entries, as in EV-C.
- Device-binding proofs are out of scope (A.9.5 c)); their challenge is not in this model.

Setting:
- `Stmt 0 = StmtB`, `Stmt (i+1) = StmtR`; likewise for `Proof` and `Commit` (`annexFam`).
- `H = HashIn StmtB CommitB StmtR CommitR` (Jx's tagged hash input, copied), with
  `hashIn 0 = .inl` and `hashIn (i+1) = .inr`.
- `ok` is exactly the rest of verify_presentation, as in Jx's `Setting.ok`, so that `ε` stays the
  verifier's acceptance probability.

DR-TOP's other hypotheses (the registry has the date-range plugin; each entry `p_i` is a
date-range entry of the request; for the validity period, both entries name credential `k₀`,
with encode_date_params params) are not Lean hypotheses and not part of `ok`: they stay on the
ACL2 side, and the instance theorems quantify over every `A`.

Targets (`Star/Instance/Statements.lean`): the BBS pair is `(proof 0 o, π₂ 0)`; entry `e` gets
the range pair `(proof (e+1) o, π₂ (e+1))`; for `k = 2` one `StarPairs` gives both A3b hypotheses
of `dr-top-validity` (`acl2/a7/date/top.lisp:1915–1916`).

Definitions only; the one proof is `annexHashIn_inj`, the injectivity field of the setting.
-/

namespace Star

/-- The input of the one random oracle, tagged: BBS hash inputs on the left, range hash inputs
on the right (copied from Jx's `HashIn`). -/
abbrev HashIn (StmtB CommitB StmtR CommitR : Type) : Type :=
  (StmtB × CommitB) ⊕ (StmtR × CommitR)

/-- The family of proof `i`'s types: `B` for proof `0`, `R` for proofs `1, …, k`. -/
def annexFam {k : ℕ} (B R : Type) : Fin (k + 1) → Type
  | ⟨0, _⟩ => B
  | ⟨_ + 1, _⟩ => R

/-- The data of the annex instance: the two proof systems, and how an output carries its BBS
proof and its `k` range proofs. -/
structure AnnexData (k : ℕ) (StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type) where
  /-- The BBS proof system (ProofVerify, compact form). -/
  fsB : CompactFS StmtB ProofB CommitB Chal
  /-- The range proof system (range_proof_verify, compact form). -/
  fsR : CompactFS StmtR ProofR CommitR Chal
  /-- The BBS statement of an output. -/
  stmtB : Out → StmtB
  /-- The BBS proof of an output. -/
  proofB : Out → ProofB
  /-- The range statement of entry `e` of an output. -/
  stmtR : Fin k → Out → StmtR
  /-- The range proof of entry `e` of an output. -/
  proofR : Fin k → Out → ProofR
  /-- The rest of the verifier's acceptance: every check of verify_presentation except the
  `k + 1` challenge equations (as Jx's `Setting.ok`). -/
  ok : Out → Bool

variable {k : ℕ} {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

namespace AnnexData

variable (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)

/-- Proof `i`'s proof system: BBS for `0`, range for the others. -/
def fs : (i : Fin (k + 1)) →
    CompactFS (annexFam StmtB StmtR i) (annexFam ProofB ProofR i) (annexFam CommitB CommitR i) Chal
  | ⟨0, _⟩ => A.fsB
  | ⟨_ + 1, _⟩ => A.fsR

/-- Proof `i`'s statement: the BBS statement for `0`, entry `e`'s range statement for `e + 1`. -/
def stmt : (i : Fin (k + 1)) → Out → annexFam StmtB StmtR i
  | ⟨0, _⟩ => A.stmtB
  | ⟨e + 1, h⟩ => A.stmtR ⟨e, Nat.lt_of_succ_lt_succ h⟩

/-- Proof `i`: the BBS proof for `0`, entry `e`'s range proof for `e + 1`. -/
def proof : (i : Fin (k + 1)) → Out → annexFam ProofB ProofR i
  | ⟨0, _⟩ => A.proofB
  | ⟨e + 1, h⟩ => A.proofR ⟨e, Nat.lt_of_succ_lt_succ h⟩

end AnnexData

/-- The tagged hash input of proof `i`: `.inl` for the BBS proof, `.inr` for a range proof. -/
def annexHashIn : (i : Fin (k + 1)) → annexFam StmtB StmtR i → annexFam CommitB CommitR i →
    HashIn StmtB CommitB StmtR CommitR
  | ⟨0, _⟩, s, c => .inl (s, c)
  | ⟨_ + 1, _⟩, s, c => .inr (s, c)

/-- The tagged hash input of each proof determines its statement and first message. -/
theorem annexHashIn_inj : ∀ (i : Fin (k + 1)) (s : annexFam StmtB StmtR i)
    (c : annexFam CommitB CommitR i) (s' : annexFam StmtB StmtR i)
    (c' : annexFam CommitB CommitR i), annexHashIn i s c = annexHashIn i s' c' →
    s = s' ∧ c = c'
  | ⟨0, _⟩, _, _, _, _, h => Prod.mk.inj (Sum.inl.inj h)
  | ⟨_ + 1, _⟩, _, _, _, _, h => Prod.mk.inj (Sum.inr.inj h)

/-- **The annex setting**: proof `0` is the BBS proof, proof `e + 1` the range proof of entry
`e`, all hashed into one random oracle on tagged inputs. -/
def annexSetting (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    StarSetting (k + 1) (annexFam StmtB StmtR) (annexFam ProofB ProofR)
      (annexFam CommitB CommitR) (HashIn StmtB CommitB StmtR CommitR) Chal Out where
  fs := A.fs
  stmt := A.stmt
  proof := A.proof
  hashIn := annexHashIn
  hashIn_inj := annexHashIn_inj
  ok := A.ok

end Star
