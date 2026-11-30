-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.Pairs
import Agm.Proofs.LinearSound
import Agm.Proofs.BbsRep
import Agm.Proofs.RangeRep
import Agm.Annex

/-!
# P4 The annex instantiation

- `annexBadBound`: one bad set per tagged hash input, bounded by `ℓ_max = max ℓ_B ℓ_R`;
- `annexInst_sound`: every proof's instance is sound when the BBS and range instances are;
- `annexTheoremB`: Theorem B for the annex (`theoremBPairs`, then Theorem A's
  `annexStarPairs_iff` for the BBS pair and `annexEntryPairs` for A3b of every entry);
- `annexAgm`: the same for the group-level BBS and range instances;
- `Bbs.instSound`, `Range.instSound`, `annexAgm_ell`: the two instances are sound (`N ≥ 2^66` for
  BBS), with `ℓ_max = 1`, so `annexAgm`'s hypotheses hold and its loss is `(q + k + 1)/N`.
-/

namespace Agm

open OracleComp OracleSpec ENNReal Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]
variable {k : ℕ} {StmtB ProofB CommitB StmtR ProofR CommitR Out : Type}

/-- **One bad set per tagged hash input** (`annexBadBoundStatement`). -/
theorem annexBadBound (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR F Out)
    (IB : AlgInst F G A.fsB) (IR : AlgInst F G A.fsR) : annexBadBoundStatement A IB IR := by
  intro hB hR B h E
  cases h with
  | inl p => exact (hB _ _ _ _).trans (le_max_left _ _)
  | inr p => exact (hR _ _ _ _).trans (le_max_right _ _)

/-- Every proof's instance is sound when the BBS and range instances are. -/
theorem annexInst_sound (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR F Out)
    (IB : AlgInst F G A.fsB) (IR : AlgInst F G A.fsR) (hB : IB.Sound) (hR : IR.Sound) :
    ∀ i, (annexInst A IB IR i).Sound
  | ⟨0, _⟩ => hB
  | ⟨_ + 1, _⟩ => hR

variable [SampleableType F] [Fintype F] [DecidableEq F] [DecidableEq G]
variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]

/-- **Theorem B for the annex** (`annexTheoremBStatement`). -/
theorem annexTheoremB (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR F Out)
    (IB : AlgInst F G A.fsB) (IR : AlgInst F G A.fsR) : annexTheoremBStatement A IB IR := by
  intro E ER env Inp P inp gens q hB hR hq
  refine (theoremBPairs (annexAlg A IB IR) E ER env Inp P inp gens q
    (annexInst_sound A IB IR hB hR) (annexBadBound A IB IR hB.1 hR.1) hq).trans
    (prEvent_mono_of_support _ _ _ fun r _ hev => ?_)
  obtain ⟨hacc, hok, hpr⟩ := hev
  refine ⟨hacc, hok, ?_⟩
  rcases hpr with ⟨π₂, hp⟩ | hrel
  · exact Or.inl ⟨π₂, ((annexStarPairs_iff A r.out π₂).mp hp).1,
      fun e => annexEntryPairs A r.out π₂ hp e⟩
  · exact Or.inr hrel

variable {G2 GT CtxB CtxR : Type} [AddCommGroup G2] [Module F G2] [AddCommGroup GT] [Module F GT]
variable [DecidableEq GT] [DecidableEq CtxB] [DecidableEq CtxR]

/-- **Theorem B for the annex with the BBS and range instances** (`annexAgmStatement`). -/
theorem annexAgm (pd : Bbs.PairingData F G G2 GT) (stmtB : Out → Bbs.Stmt F G CtxB)
    (proofB : Out → Bbs.Proof F) (stmtR : Fin k → Out → Range.Stmt G CtxR)
    (proofR : Fin k → Out → Range.Proof F G) (ok : Out → Bool) :
    annexAgmStatement pd stmtB proofB stmtR proofR ok :=
  annexTheoremB _ _ _

omit [SampleableType F] [Fintype F] [DecidableEq CtxB] [DecidableEq CtxR] in
/-- `ℓ_max = 1` for the BBS and range instances. -/
theorem annexAgm_ell (pd : Bbs.PairingData F G G2 GT) (stmtB : Out → Bbs.Stmt F G CtxB)
    (proofB : Out → Bbs.Proof F) (stmtR : Fin k → Out → Range.Stmt G CtxR)
    (proofR : Fin k → Out → Range.Proof F G) (ok : Out → Bool) :
    (annexAlg (annexData pd stmtB proofB stmtR proofR ok) (Bbs.inst pd) Range.inst).ell = 1 :=
  rfl

omit [SampleableType F] [DecidableEq CtxB] [DecidableEq CtxR] in
/-- **The BBS instance is sound** for `N ≥ 2^66`. -/
theorem Bbs.instSound {Ctx : Type} (pd : Bbs.PairingData F G G2 GT)
    (hF : 2 ^ 66 ≤ Fintype.card F) : (Bbs.inst (Ctx := Ctx) pd).Sound :=
  (linFormSound (Bbs.lin pd) (Bbs.verifier pd) (Bbs.respond pd) (Bbs.rowAssemble pd)
    (Bbs.repSound pd) (Bbs.secondExists pd hF)).1

omit [SampleableType F] [Fintype F] [DecidableEq F] in
/-- **The range instance is sound.** -/
theorem Range.instSound {Ctx : Type} : (Range.inst (F := F) (G := G) (Ctx := Ctx)).Sound :=
  (linFormSound Range.lin Range.verifier Range.respond Range.rowAssemble Range.repSound
    Range.secondExists).1

end Agm
