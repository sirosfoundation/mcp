-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.S2Pair
import Star.Instance.Statements
import StarSharp.Instance.Statements

/-!
# S0.18 The instance BBS plus date range (slot 1)

On Theorem A's annex instance (`Star.AnnexData k …`, `Star.annexSetting`: one BBS proof and `k`
range proofs, one random oracle onto the scalars, tagged hash inputs), every proof is in slot 1
with the identity view: two answers are compatible when they differ (`annexSlots`, `ell = 1`).

Statements:
- `annexSlotBoundStatement`: the slot's bound holds (`ell = 1`: only the centre itself is
  incompatible);
- `annexCompatPairsIffStatement`: the socket's compatible pairs are Theorem A's star pairs;
- `annexExtractorEqStatement`: on this instance the socket extractor **is** Theorem A's star
  extractor (the pool already excludes the centre's answer);
- `annexSocketExtractionStatement`: (X′) at `d = m` for the instance, with `ℓ = 1`; its loss is
  Theorem A's `(k+1)(q+k+1)/N`;
- `annexSocketExtractionSharpStatement` (top): under `RangeStmtEntryInj` (star-sharp, from RP-7),
  `ℓ = 1` and `d = 1`: loss `(q+k+1)/N`, as star-sharp's `annexStarExtractionSharp`.

The date-range plugin's own properties, the hypotheses of the socket's other statements, are
statements RP-3 (completeness), RP-4 (special soundness) and RP-5 (privacy for each challenge) in
ACL2, matched as now; the core's are CD-9, CD-10, NP-2 and NP-9.

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {k : ℕ} {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}
variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- Every proof of the annex instance in slot 1 with the identity view, `ell = 1`. -/
def annexSlots : Fin (k + 1) → PairSlot Chal := fun _ => slot1 id 1

/-- The slot's bound holds. -/
def annexSlotBoundStatement : Prop := ∀ i : Fin (k + 1), (annexSlots (Chal := Chal) i).Bound

/-- The socket's compatible pairs are Theorem A's star pairs. -/
def annexCompatPairsIffStatement
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (o : Out) (π₂ : (i : Fin (k + 1)) → annexFam ProofB ProofR i),
    CompatPairs (annexSetting A) annexSlots o π₂ ↔ StarPairs (annexSetting A) o π₂

/-- On the instance, the socket extractor is Theorem A's star extractor. -/
def annexExtractorEqStatement
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec (HashIn StmtB CommitB StmtR CommitR) Chal) Out) (q : ℕ),
    socketExtractor (annexSetting A) (fun i => (annexSlots i).compat) P q =
      starExtractor (annexSetting A) P q

/-- (X′) at `d = m` for the annex instance, `ℓ = 1`. -/
def annexSocketExtractionStatement
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  socketExtractionCardStatement (annexSetting A) annexSlots 1

/-- **(X′) for the annex instance, sharp** (top): under `RangeStmtEntryInj`, `ℓ = 1`, `d = 1`. -/
def annexSocketExtractionSharpStatement
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  A.RangeStmtEntryInj →
  ∀ (P : OracleComp (ProverSpec (HashIn StmtB CommitB StmtR CommitR) Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun (annexSetting A) P}[b = true] -
        ((q + (k + 1)) : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← socketExtractor (annexSetting A) (fun i => (annexSlots i).compat) P q}[
        ∃ o π₂, r.1 = some (o, π₂) ∧ A.ok o = true ∧ CompatPairs (annexSetting A) annexSlots o π₂]

end Socket
