-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Bbs.KeyRec

/-!
# B0.15 The two reductions for the annex game (Lemma L5)

The annex game for issuer key `x`: the annex setting `annexAt pair bp2 (x·BP2) ao` (the BBS checks
use `W = x·BP2`), the prover on input `inp W` (it gets the issuer key), the honest environment
`honestEnv ip x n0 nh genLbl` with the G1 base point `g` and uniform challenge elements `t = y·g`
(generators and hash-to-curve answers), one run (`relRun`).

* `annexRelDLStatement` (**R1**): Lemma L5's first case, `relDLStatement` for this game, with the
  reduction named: `affReduction (relFinder …)`.
* `annexKeyRecStatement` (**R2**): Lemma L5's second case and Lemma L3's (ii), with the reduction
  named: `annexKeyRecReduction`, in the key-recovery experiment of annex assumption a).

Definitions only; no proofs.
-/

namespace Agm.Bbs

open OracleComp OracleSpec ENNReal Polynomial Star

/-- The projections of the annex output: the BBS statement and proof, the range statements and
proofs of the `k` entries, and `ok`. -/
structure AnnexOut (F G CtxB CtxR Out : Type) (k : ℕ) where
  stmtB : Out → Stmt F G CtxB
  proofB : Out → Proof F
  stmtR : Fin k → Out → Range.Stmt G CtxR
  proofR : Fin k → Out → Range.Proof F G
  ok : Out → Bool

/-- The tagged hash input of the annex game. -/
abbrev AnnexH (F G CtxB CtxR : Type) :=
  HashIn (Stmt F G CtxB) (Commit G) (Range.Stmt G CtxR) (Range.Commit G)

variable {F G G2 GT Lbl CtxB CtxR Out : Type} {k : ℕ}
variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G2] [Module F G2]
variable [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT] [DecidableEq Lbl]
variable [DecidableEq CtxB] [DecidableEq CtxR] [SampleableType F] [Fintype F]

/-- **The annex setting for issuer key `W`** (the BBS instance and the range instance). -/
noncomputable abbrev annexAt (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 W : G2)
    (ao : AnnexOut F G CtxB CtxR Out k) :=
  annexAlg (annexData ⟨pair, bp2, W⟩ ao.stmtB ao.proofB ao.stmtR ao.proofR ao.ok)
    (inst (Ctx := CtxB) ⟨pair, bp2, W⟩) (Range.inst (F := F) (G := G) (Ctx := CtxR))

/-- `e` of the BBS witness, if the extractor returned one. -/
noncomputable def bbsE {pair : G →ₗ[F] G2 →ₗ[F] GT} {bp2 W : G2}
    {ao : AnnexOut F G CtxB CtxR Out k} (r : AlgResult (annexAt pair bp2 W ao)) : Option F :=
  match r.ext ⟨0, Nat.succ_pos k⟩ with
  | some (.inl w) => some (getF w 0)
  | _ => none

/-- **R1 for the annex game** (for each issuer key `x`; the prover gets `W = x·BP2`). -/
def annexRelDLStatement (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2) (ip : IssuerParams F)
    (n0 nh : ℕ) (genLbl : List Lbl) (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out) (inp : G2 → Inp)
    (g : G) (x : F) : Prop :=
  relDLStatement (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
    (inp (x • bp2)) g

open Classical in
/-- **The key-recovery reduction** (see `Agm/Bbs/KeyRec.lean`). It runs the prover on `W` and the
received elements `g`, then the generators (the first `n0` of the challenge elements `ts`); the
hash-to-curve answers are the further `nh` (`signEnv`). -/
noncomputable def annexKeyRecReduction (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
    (ip : IssuerParams F) (n0 nh : ℕ) (genLbl : List Lbl) (ao : AnnexOut F G CtxB CtxR Out k)
    {Inp : Type} (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out)
    (inp : G2 → Inp) :
    G → (Fin (n0 + nh) → G) → G2 → OracleComp (unifSpec + signSpec F G) F := fun g ts W => do
  let z ← algRunSt (annexAt pair bp2 W ao) (signEnv n0 nh genLbl ts) P (inp W)
    (g :: List.ofFn fun i : Fin n0 => ts (Fin.castAdd nh i))
  let fromRel : Finset F := match relOf _ z.1 with
    | some v => (keyPoly ip.iP1 v z.2.issued).roots.toFinset
    | none => ∅
  let fromWit : Finset F := match bbsE z.1 with
    | some e => {-e}
    | none => ∅
  pure (if h : ∃ c ∈ fromRel ∪ fromWit, c • bp2 = W then Classical.choose h else 0)

/-- **R2 for the annex game**: a relation whose translation vanishes, or `x = −e` from the BBS
witness, gives issuer-key recovery, with the reduction named, up to `q_s²/N` for colliding `e`.
The prover gets `W = x·BP2`. `q_s` bounds the issuance requests and `nh` the hash-to-curve
requests (the budget of fresh challenge elements of both environments); `BP2 ≠ 0` makes the key
check `c·BP2 = W` exact. -/
def annexKeyRecStatement (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2) (ip : IssuerParams F)
    (n0 nh : ℕ) (genLbl : List Lbl) (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out) (inp : G2 → Inp)
    (g : G) (qs : ℕ) : Prop :=
  g ≠ 0 → bp2 ≠ 0 → ip.WF n0 →
    (∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun x => isIssueReq x.value.data = true) qs) →
    (∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun x => isH2cReq x.value.data = true) nh) →
    Pr{let x ← $ᵗ F; let y ← $ᵗ (Fin (n0 + nh) → F)
       let z ← relRun (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
         (inp (x • bp2)) g (fun i => y i • g)}[
        (∃ v, relOf _ z.1 = some v ∧ translate v z.2 = 0) ∨ bbsE z.1 = some (-x)] ≤
      Pr{let b ← keyRecExperiment ip n0 nh g bp2
          (annexKeyRecReduction pair bp2 ip n0 nh genLbl ao P inp)}[b = true] +
        ((qs * qs : ℕ) : ℝ≥0∞) / Fintype.card F

end Agm.Bbs
