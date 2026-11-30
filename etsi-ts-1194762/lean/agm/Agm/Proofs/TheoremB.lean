-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.RunSound
import Agm.Statements

/-!
# P2.6 Theorem B

`algRun_loss`: one run is accepted without witnesses for all proofs and without an explicit
relation with probability at most `(q·ℓ + m)/N`: the prover phase contributes `q·ℓ/N`
(`simulate_bad`), the verifier's queries `m/N` (`loop_bad`), and outside both bad events the run is
sound (`run_sound`). `theoremB` is `theoremBStatement`.
-/

namespace Agm

open OracleComp OracleSpec GroupModel.Interaction Star
open scoped ENNReal

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [SampleableType F] [Fintype F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type}
variable [DecidableEq F] [DecidableEq H] [DecidableEq G]

/-- The loss of one run. -/
theorem algRun_loss (A : AlgStarSetting F G m Stmt Proof Commit H Out) {E : Type} {ER : E → Type}
    (env : Env unifSpec G E ER) {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp)
    (gens : List G) (q : ℕ) (hS : ∀ i, (A.inst i).ExtractSound) (hB : A.BadBound)
    (hq : IsQueryBoundP (P.main ⟨inp, fun _ => gens⟩) (fun x => x.value.data.isHash = true) q) :
    Pr{let r ← algRun A env P inp gens}[r.acc = true ∧ ¬ (AllWitnesses A r ∨ HasRelation A r)] ≤
      (q : ℝ≥0∞) * ((A.ell : ℝ≥0∞) / Fintype.card F) + (m : ℝ≥0∞) / Fintype.card F := by
  simp only [algRun, algRunSt, prEvent_map]
  refine le_trans (prEvent_bind_le_prEvent_add_of_support _ _ (fun _ => False) _
    (ε := (q : ℝ≥0∞) * ((A.ell : ℝ≥0∞) / Fintype.card F) + (m : ℝ≥0∞) / Fintype.card F)
    fun σ₀ _ _ => ?_) (by simp)
  refine le_trans (prEvent_bind_le_prEvent_add_of_support _ _ (fun x => StBad A x.2) _
    (ε := (m : ℝ≥0∞) / Fintype.card F) fun x hx hxb => ?_) (add_le_add ?_ le_rfl)
  · obtain ⟨out, st⟩ := x
    have hinv := simulate_inv A env _ _ (inv_empty A gens σ₀)
      (P.algebraic ⟨inp, fun _ => gens⟩) out st hx
    simp only [bind_pure_comp, prEvent_map]
    refine le_trans (prEvent_mono_of_support _ _ _ fun y hy hev => ?_)
      (loop_bad A m (fun i => A.S.hashOf i out.value.data)
        (fun j => (A.S.fs j).chal (A.S.stmt j out.value.data) (A.S.proof j out.value.data)) st)
    obtain ⟨ω, st'⟩ := y
    by_contra hvb
    exact hev.2 (run_sound A hS st st' hinv hxb out.value.data ω hy hev.1 hvb)
  · exact simulate_bad A hB env _ q hq _ (inv_empty A gens σ₀) (not_stBad_empty A gens σ₀)
      (P.algebraic ⟨inp, fun _ => gens⟩)

/-- **Theorem B** (`theoremBStatement`). -/
theorem theoremB (A : AlgStarSetting F G m Stmt Proof Commit H Out) : theoremBStatement A := by
  intro E ER env Inp P inp gens q hSound hB hq
  have hloss := algRun_loss A env P inp gens q (fun i => (hSound i).2.1) hB hq
  have hsplit : Pr{let r ← algRun A env P inp gens}[r.acc = true] ≤
      Pr{let r ← algRun A env P inp gens}[r.acc = true ∧ (AllWitnesses A r ∨ HasRelation A r)] +
        Pr{let r ← algRun A env P inp gens}[r.acc = true ∧
          ¬ (AllWitnesses A r ∨ HasRelation A r)] := by
    refine (prEvent_mono _ _ _ fun r hr => ?_).trans (prEvent_or_le _ _ _)
    by_cases hg : AllWitnesses A r ∨ HasRelation A r
    · exact Or.inl ⟨hr, hg⟩
    · exact Or.inr ⟨hr, hg⟩
  refine tsub_le_iff_right.mpr (hsplit.trans (add_le_add le_rfl (hloss.trans (le_of_eq ?_))))
  rw [Nat.cast_add, Nat.cast_mul, ENNReal.add_div, mul_div_assoc]

end Agm
