-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.TheoremB

/-!
# P2.7 Witnesses give StarPairs; Theorem B with StarPairs

- `witnessPairs` (`witnessPairsStatement`): the second proofs of witnesses of an accepted
  output are Theorem A's `StarPairs`;
- `algRun_acc`: an accepted result of one run has `ok` and passes every proof's checks;
- `theoremBPairs` (`theoremBPairsStatement`): Theorem B with `StarPairs`.
-/

namespace Agm

open OracleComp OracleSpec Star
open scoped ENNReal

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type}

/-- **Witnesses give StarPairs** (`witnessPairsStatement`). -/
theorem witnessPairs [DecidableEq F] (A : AlgStarSetting F G m Stmt Proof Commit H Out) :
    witnessPairsStatement A := by
  intro hSS o ω w hacc hrel i
  exact hSS i _ _ (w i) (hrel i) ((accepts_proof A o ω hacc i).1)

variable [SampleableType F] [Fintype F] [DecidableEq F] [DecidableEq H] [DecidableEq G]

omit [Fintype F] in
/-- An accepted result of one run has `ok` and passes every proof's checks. -/
theorem algRun_acc (A : AlgStarSetting F G m Stmt Proof Commit H Out) {E : Type}
    {ER : E → Type} (env : Env unifSpec G E ER) {Inp : Type} (P : AlgProver F G H E ER Inp Out)
    (inp : Inp) (gens : List G) (r : AlgResult A) (hr : r ∈ support (algRun A env P inp gens))
    (hacc : r.acc = true) :
    A.S.ok r.out = true ∧
      ∀ i, (A.S.fs i).checks (A.S.stmt i r.out) (A.S.proof i r.out) = true := by
  simp only [algRun, algRunSt, support_map, Set.mem_image] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨_, _, x, _, y, _, rfl⟩ := hp
  refine ⟨?_, fun i => (accepts_proof A _ _ hacc i).1⟩
  have h := hacc
  simp only [StarSetting.accepts, Bool.and_eq_true] at h
  exact h.1

/-- **Theorem B with StarPairs** (`theoremBPairsStatement`). -/
theorem theoremBPairs (A : AlgStarSetting F G m Stmt Proof Commit H Out) :
    theoremBPairsStatement A := by
  intro E ER env Inp P inp gens q hSound hB hq
  refine (theoremB A E ER env Inp P inp gens q hSound hB hq).trans
    (prEvent_mono_of_support _ _ _ fun r hr hev => ?_)
  obtain ⟨hok, hck⟩ := algRun_acc A env P inp gens r hr hev.1
  refine ⟨hev.1, hok, ?_⟩
  rcases hev.2 with hall | hrel
  · left
    let w : (i : Fin m) → (A.inst i).Wit (A.S.stmt i r.out) := fun i => Classical.choose (hall i)
    exact ⟨secondProofs A r.out w, fun i =>
      (hSound i).2.2 _ _ (w i) (Classical.choose_spec (hall i)).2 (hck i)⟩
  · exact Or.inr hrel

end Agm
