-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Linear
import Agm.Game

/-!
# B0.5 Statements: Theorem B, Lemma L1–L2 for linear forms, the StarPairs corollary

Notation: `N = |F|` (the challenge space), `q` bounds the prover's hash requests, `m` is the
number of proofs, `ℓ_max = A.ell` (the bad-set bound per hash input). `ε` is the acceptance
probability of the run (`Pr[r.acc]`). Probabilities are in `ℝ≥0∞`, where subtraction truncates
at 0.

* `theoremBStatement A` (**Theorem B**): for every environment, every algebraic prover with at
  most `q` hash requests and every list of honest generators, if every instance is sound and
  the setting's bad sets have at most `ℓ_max` elements, then
  `ε − (q·ℓ_max + m)/N ≤ Pr[accepted ∧ (witnesses for all m proofs ∨ an explicit relation)]`,
  from **one run** (`algRun`). The proof will not depend on which proof types occur: it uses only
  `AlgInst.Sound` and C1/C2. The relation leads to rel-DL (`Agm/RelDL.lean`) or to issuer-key
  recovery (`Agm/Bbs/KeyRec.lean`, `Agm/Bbs/Reductions.lean`).
* `linFormSoundStatement L` (**Lemma L1 and L2**, generic): the five instance conditions of a
  linear form give a sound instance with `ℓ = 1`.
* `witnessPairsStatement A`: witnesses of the proofs of an accepted output give `StarPairs` for
  that output, by second proofs; `theoremBPairsStatement A` is Theorem B with that conclusion.

Definitions only; no proofs.
-/

namespace Agm

open OracleComp OracleSpec ENNReal Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

section linear
variable {Stmt Proof Commit : Type}

/-- **Lemma L1 and L2 for linear forms** (generic): if a linear form's verifier is in linear form,
`respond` and `row` behave, its explanation vectors are right and good second challenges exist,
then its instance is sound, with at most one bad challenge per query. -/
def linFormSoundStatement {fs : CompactFS Stmt Proof Commit F} (L : LinForm F G fs) : Prop :=
  L.Verifier → L.Respond → L.RowAssemble → L.RepSound → L.SecondExists →
    L.toAlgInst.Sound ∧ L.toAlgInst.ell = 1

end linear

variable [SampleableType F] [Fintype F] [DecidableEq F] [DecidableEq G]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type} [DecidableEq H]

/-- **Theorem B** (see the module docstring). -/
def theoremBStatement (A : AlgStarSetting F G m Stmt Proof Commit H Out) : Prop :=
  ∀ (E : Type) (ER : E → Type) (env : Env unifSpec G E ER) (Inp : Type)
    (P : AlgProver F G H E ER Inp Out) (inp : Inp) (gens : List G) (q : ℕ),
    (∀ i, (A.inst i).Sound) → A.BadBound →
    IsQueryBoundP (P.main ⟨inp, fun _ => gens⟩) (fun x => x.value.data.isHash = true) q →
    Pr{let r ← algRun A env P inp gens}[r.acc = true] -
        ((q * A.ell + m : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      Pr{let r ← algRun A env P inp gens}[r.acc = true ∧ (AllWitnesses A r ∨ HasRelation A r)]

/-- The second proofs built from witnesses of the proofs of `o`. -/
noncomputable def secondProofs (A : AlgStarSetting F G m Stmt Proof Commit H Out) (o : Out)
    (w : (i : Fin m) → (A.inst i).Wit (A.S.stmt i o)) : (i : Fin m) → Proof i :=
  fun i => (A.inst i).second (A.S.stmt i o) (A.S.proof i o) (w i)

/-- **Witnesses give StarPairs**: for an accepted output `o` and witnesses of all its proofs,
the second proofs give Theorem A's `StarPairs` for the same `o`. -/
def witnessPairsStatement (A : AlgStarSetting F G m Stmt Proof Commit H Out) : Prop :=
  (∀ i, (A.inst i).SecondSound) →
    ∀ (o : Out) (ω : Fin m → F) (w : (i : Fin m) → (A.inst i).Wit (A.S.stmt i o)),
      A.S.accepts o ω = true → (∀ i, (A.inst i).rel _ (A.S.proof i o) (w i)) →
        StarPairs A.S o (secondProofs A o w)

/-- **Theorem B with StarPairs**: one run gives, with the same loss, an accepted output with
Theorem A's `StarPairs` for it, or an explicit relation. -/
def theoremBPairsStatement (A : AlgStarSetting F G m Stmt Proof Commit H Out) : Prop :=
  ∀ (E : Type) (ER : E → Type) (env : Env unifSpec G E ER) (Inp : Type)
    (P : AlgProver F G H E ER Inp Out) (inp : Inp) (gens : List G) (q : ℕ),
    (∀ i, (A.inst i).Sound) → A.BadBound →
    IsQueryBoundP (P.main ⟨inp, fun _ => gens⟩) (fun x => x.value.data.isHash = true) q →
    Pr{let r ← algRun A env P inp gens}[r.acc = true] -
        ((q * A.ell + m : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      Pr{let r ← algRun A env P inp gens}[r.acc = true ∧ A.S.ok r.out = true ∧
        ((∃ π₂, StarPairs A.S r.out π₂) ∨ HasRelation A r)]

end Agm
