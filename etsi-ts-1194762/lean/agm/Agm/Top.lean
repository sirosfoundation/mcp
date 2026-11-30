-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Bbs.Reductions

/-!
# B0.16 The annex composition: Theorem B, R1 and R2 in one statement

`annexConcreteStatement` is the concrete bound the paper quotes, for the annex game with a uniform
issuer key `x`, the prover on input `inp W` with `W = x·BP2`, the G1 base point `g` (BP1) first
among its received elements, and uniform challenge elements `t = y·g` (generators and
hash-to-curve answers):

`Pr[accepted] − (q + k + 1)/N − Adv_DL(R1) − 1/N − Adv_keyrec(R2) − q_s²/N
   ≤ Pr[accepted ∧ ok ∧ the BBS pair ∧ A3b for every entry, with the shared BBS pair]`,

where `Adv_DL(R1)` is the success of the DL adversary that samples `x` and runs the named
reduction `affReduction (relFinder …)`, and `Adv_keyrec(R2)` that of the
named reduction `annexKeyRecReduction` in annex assumption a)'s key-recovery experiment. `ℓ = 1`
for both instances. Hypotheses: `g ≠ 0` (the G1 base point), `BP2 ≠ 0`, well-formed issuer
parameters, the hash, issuance and hash-to-curve bounds, and `N ≥ 2^66` (second transcripts
exist; BLS12-381 has `N ≈ 2^255`).

It follows from Theorem B for the annex (`annexTheoremBStatement`), the instance statements
(`linFormSoundStatement`, `bbsLinFormStatement`, `rangeLinFormStatement`), `witnessPairsStatement`
with Theorem A's `annexEntryPairs` (imported), and R1 and R2.

Definitions only; no proofs.
-/

namespace Agm.Bbs

open OracleComp OracleSpec ENNReal Star

variable {F G G2 GT Lbl CtxB CtxR Out : Type} {k : ℕ}
variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G2] [Module F G2]
variable [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT] [DecidableEq Lbl]
variable [DecidableEq CtxB] [DecidableEq CtxR] [SampleableType F] [Fintype F]

/-- **The annex composition** (see the module docstring). -/
def annexConcreteStatement (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2) (ip : IssuerParams F)
    (n0 nh : ℕ) (genLbl : List Lbl) (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out) (inp : G2 → Inp)
    (g : G) (q qs : ℕ) : Prop :=
  g ≠ 0 → bp2 ≠ 0 → ip.WF n0 → 2 ^ 66 ≤ Fintype.card F →
    (∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun x => x.value.data.isHash = true) q) →
    (∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun x => isIssueReq x.value.data = true) qs) →
    (∀ (W : G2) (gens : List G), IsQueryBoundP (P.main ⟨inp W, fun _ => gens⟩)
      (fun x => isH2cReq x.value.data = true) nh) →
    Pr{let x ← $ᵗ F; let y ← $ᵗ (Fin (n0 + nh) → F)
       let z ← relRun (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
         (inp (x • bp2)) g (fun i => y i • g)}[z.1.acc = true] -
        ((q + k + 1 + 1 + qs * qs : ℕ) : ℝ≥0∞) / Fintype.card F -
        Pr{let x ← $ᵗ F
           let b ← DiffieHellman.dlogExperiment g (affReduction
             (relFinder (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
               (inp (x • bp2))))}[b = true] -
        Pr{let b ← keyRecExperiment ip n0 nh g bp2
            (annexKeyRecReduction pair bp2 ip n0 nh genLbl ao P inp)}[b = true] ≤
      Pr{let x ← $ᵗ F; let y ← $ᵗ (Fin (n0 + nh) → F)
         let z ← relRun (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl) P
           (inp (x • bp2)) g (fun i => y i • g)}[z.1.acc = true ∧ ao.ok z.1.out = true ∧
        ∃ π₂ : (i : Fin (k + 1)) → annexFam (Proof F) (Range.Proof F G) i,
          (fs ⟨pair, bp2, x • bp2⟩).TranscriptPair (ao.stmtB z.1.out) (ao.proofB z.1.out) (π₂ 0) ∧
          ∀ e : Fin k, A3b (annexData ⟨pair, bp2, x • bp2⟩ ao.stmtB ao.proofB ao.stmtR ao.proofR
            ao.ok) z.1.out (π₂ 0) e (π₂ e.succ)]

end Agm.Bbs
