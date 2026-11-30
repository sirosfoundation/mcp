-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Link
import Star.Instance.Annex

/-!
# B0.12 The annex instantiation: the two instances on Theorem A's annex setting

`annexAlg A IB IR` attaches an instance to each proof of Theorem A's `annexSetting A` (imported
unchanged from `lean/star`): `IB` to the BBS proof (proof `0`) and `IR` to every range proof
(proofs `1, …, k`). The hash input is Theorem A's tagged `HashIn`, so C2 is `annexHashIn_inj`, and
C1 holds by definition (`annexGroupsOf`).

* `annexBadOf`, `annexBadBoundStatement`: one bad set per tagged hash input, `ℓ_max = max ℓ_B ℓ_R`.
* `annexTheoremBStatement A IB IR`: Theorem B for the annex setting, with the conclusion in
  Theorem A's terms: one run gives, with loss `(q·ℓ_max + k + 1)/N`, an accepted output `o` with
  `ok o` and, for some second proofs `π₂`, the BBS transcript pair as its own conjunct (as in
  `annexStarPairs_iff`, so that `k = 0` still gives it) and the A3b hypothesis of every entry with
  the shared BBS pair (`A3b`, the hypothesis of DR-TOP, through `StarPairs` and
  `annexEntryPairs`), or an explicit relation. For `k = 2`, `annexValidityPairs` gives both A3b hypotheses of `dr-top-validity`.
* `annexData pd …`: the annex data whose proof systems are the group-level models of this
  folder (`Bbs.fs pd`, `Range.fs`), and `annexAgmStatement`: the statement above for it, with the
  instances `Bbs.inst pd` and `Range.inst`.

Definitions only; the two proofs are `annexGroupsOf_hashIn` (C1) and `annexBad_sub`, both by
cases on the proof index, as Theorem A's `annexHashIn_inj`.
-/

namespace Agm

open OracleComp OracleSpec ENNReal Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]
variable {k : ℕ} {StmtB ProofB CommitB StmtR ProofR CommitR Out : Type}

/-- The instance of proof `i` of the annex setting: `IB` for proof `0`, `IR` for the others. -/
def annexInst (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR F Out)
    (IB : AlgInst F G A.fsB) (IR : AlgInst F G A.fsR) :
    (i : Fin (k + 1)) → AlgInst F G ((annexSetting A).fs i)
  | ⟨0, _⟩ => IB
  | ⟨_ + 1, _⟩ => IR

/-- C1 for the tagged hash input. -/
def annexGroupsOf {A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR F Out}
    (IB : AlgInst F G A.fsB) (IR : AlgInst F G A.fsR) :
    HashIn StmtB CommitB StmtR CommitR → List G
  | .inl p => IB.groups p.1 p.2
  | .inr p => IR.groups p.1 p.2

/-- C1 holds for the proofs' hash inputs (by cases). -/
theorem annexGroupsOf_hashIn (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR F Out)
    (IB : AlgInst F G A.fsB) (IR : AlgInst F G A.fsR) :
    ∀ (i : Fin (k + 1)) s t, annexGroupsOf IB IR ((annexSetting A).hashIn i s t) =
      (annexInst A IB IR i).groups s t
  | ⟨0, _⟩, _, _ => rfl
  | ⟨_ + 1, _⟩, _, _ => rfl

/-- The bad set of a tagged hash input: the BBS instance's on the left, the range instance's
on the right (the tags separate the two proof types). -/
def annexBadOf {A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR F Out}
    (IB : AlgInst F G A.fsB) (IR : AlgInst F G A.fsR) :
    List G → HashIn StmtB CommitB StmtR CommitR → List (List F) → Finset F
  | B, .inl p, E => IB.bad B p.1 p.2 E
  | B, .inr p, E => IR.bad B p.1 p.2 E

/-- Every proof's bad set is its input's (by cases). -/
theorem annexBad_sub (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR F Out)
    (IB : AlgInst F G A.fsB) (IR : AlgInst F G A.fsR) :
    ∀ (i : Fin (k + 1)) B s t E, (annexInst A IB IR i).bad B s t E ⊆
      annexBadOf IB IR B ((annexSetting A).hashIn i s t) E
  | ⟨0, _⟩, _, _, _, _ => Finset.Subset.refl _
  | ⟨_ + 1, _⟩, _, _, _, _ => Finset.Subset.refl _

/-- **The annex algebraic star setting**, with `ℓ_max = max ℓ_B ℓ_R`. -/
def annexAlg (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR F Out)
    (IB : AlgInst F G A.fsB) (IR : AlgInst F G A.fsR) :
    AlgStarSetting F G (k + 1) (annexFam StmtB StmtR) (annexFam ProofB ProofR)
      (annexFam CommitB CommitR) (HashIn StmtB CommitB StmtR CommitR) Out where
  S := annexSetting A
  inst := annexInst A IB IR
  groupsOf := annexGroupsOf IB IR
  groupsOf_hashIn := annexGroupsOf_hashIn A IB IR
  ell := max IB.ell IR.ell
  badOf := annexBadOf IB IR
  bad_sub := annexBad_sub A IB IR

/-- The annex setting's bad sets are bounded when the instances' are. -/
def annexBadBoundStatement (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR F Out)
    (IB : AlgInst F G A.fsB) (IR : AlgInst F G A.fsR) : Prop :=
  IB.BadBound → IR.BadBound → (annexAlg A IB IR).BadBound

variable [SampleableType F] [Fintype F] [DecidableEq F] [DecidableEq G]
variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]

/-- **Theorem B for the annex setting**, concluding Theorem A's A3b for every entry. -/
def annexTheoremBStatement (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR F Out)
    (IB : AlgInst F G A.fsB) (IR : AlgInst F G A.fsR) : Prop :=
  ∀ (E : Type) (ER : E → Type) (env : Env unifSpec G E ER) (Inp : Type)
    (P : AlgProver F G (HashIn StmtB CommitB StmtR CommitR) E ER Inp Out) (inp : Inp)
    (gens : List G) (q : ℕ),
    IB.Sound → IR.Sound →
    IsQueryBoundP (P.main ⟨inp, fun _ => gens⟩) (fun x => x.value.data.isHash = true) q →
    Pr{let r ← algRun (annexAlg A IB IR) env P inp gens}[r.acc = true] -
        ((q * (annexAlg A IB IR).ell + (k + 1) : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      Pr{let r ← algRun (annexAlg A IB IR) env P inp gens}[r.acc = true ∧ A.ok r.out = true ∧
        ((∃ π₂ : (i : Fin (k + 1)) → annexFam ProofB ProofR i,
            A.fsB.TranscriptPair (A.stmtB r.out) (A.proofB r.out) (π₂ 0) ∧
              ∀ e : Fin k, A3b A r.out (π₂ 0) e (π₂ e.succ)) ∨
          HasRelation (annexAlg A IB IR) r)]

variable {G2 GT CtxB CtxR : Type} [AddCommGroup G2] [Module F G2] [AddCommGroup GT] [Module F GT]
variable [DecidableEq GT] [DecidableEq CtxB] [DecidableEq CtxR]

/-- The annex data of the group-level models: BBS for proof `0`, the range proof for proofs
`1, …, k`; any output type with its projections and `ok`. -/
def annexData (pd : Bbs.PairingData F G G2 GT) (stmtB : Out → Bbs.Stmt F G CtxB)
    (proofB : Out → Bbs.Proof F) (stmtR : Fin k → Out → Range.Stmt G CtxR)
    (proofR : Fin k → Out → Range.Proof F G) (ok : Out → Bool) :
    AnnexData k (Bbs.Stmt F G CtxB) (Bbs.Proof F) (Bbs.Commit G) (Range.Stmt G CtxR)
      (Range.Proof F G) (Range.Commit G) F Out :=
  ⟨Bbs.fs pd, Range.fs, stmtB, proofB, stmtR, proofR, ok⟩

/-- **Theorem B for the annex** with the BBS and range instances of this folder. -/
def annexAgmStatement (pd : Bbs.PairingData F G G2 GT) (stmtB : Out → Bbs.Stmt F G CtxB)
    (proofB : Out → Bbs.Proof F) (stmtR : Fin k → Out → Range.Stmt G CtxR)
    (proofR : Fin k → Out → Range.Proof F G) (ok : Out → Bool) : Prop :=
  annexTheoremBStatement (annexData pd stmtB proofB stmtR proofR ok) (Bbs.inst pd) Range.inst

end Agm
