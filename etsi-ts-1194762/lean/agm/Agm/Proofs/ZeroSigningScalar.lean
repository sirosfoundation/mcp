-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.CoreSignGuards

/-! # The zero-scalar refusal over adaptive cached signing requests

The ideal signer samples at most one independent scalar per fresh vector.
A repeated request, including a refused denominator, reads its previous
scalar. The probability of ever caching zero at an issuer address is at
most the number of signing requests divided by the field size.
-/
namespace Agm.Bbs
open OracleComp OracleSpec ENNReal

variable {F G Out : Type} [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F] [Fintype F]
variable (ip : IssuerParams F) (gv : Nat → G) (x : F)
abbrev HasZero (st : ScalarTable F) : Prop := ∃ m, st m = some 0

omit [SampleableType F] [Fintype F] in
private theorem updateZero (st : ScalarTable F) (m : List F) (e : F) (safe : ¬ HasZero st) :
    HasZero (Function.update st m (some e)) ↔ e = 0 := by
  constructor
  · rintro ⟨a,ha⟩
    by_cases h : a = m
    · simpa [h] using ha
    · exact (safe ⟨a, by simpa [Function.update_of_ne h] using ha⟩).elim
  · intro h
    exact ⟨m, by simp [h]⟩

private theorem signingZero_step (m : List F) (st : ScalarTable F) (safe : ¬ HasZero st) :
    Pr{let z ← (signImpl ip gv x m).run st}[HasZero z.2] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  cases h : st m with
  | none =>
    simpa [signImpl, StateT.run, h, prEvent_norm, updateZero st m _ safe] using
      (SampleableType.prEvent_uniformSample_eq_singleton (0 : F)).le
  | some e =>
    have ne : e ≠ 0 := fun he => safe ⟨m,he ▸ h⟩
    simp [signImpl, StateT.run, h, prEvent_norm, updateZero st m _ safe, ne]

theorem signingZero_budget (p : OracleComp (unifSpec + signSpec F G) Out) (bound : Nat)
    (budget : IsQueryBoundP p (fun t => t.isRight = true) bound) (st : ScalarTable F) (safe : ¬ HasZero st) :
    Pr{let z ← (simulateQ (QueryImpl.ofLift unifSpec (StateT (ScalarTable F) ProbComp) + signImpl ip gv x) p).run st}[
      HasZero z.2] ≤ (bound : ℝ≥0∞) / Fintype.card F := by
  induction p using OracleComp.inductionOn generalizing bound st with
  | pure a => simp [prEvent_norm, safe]
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    rcases budget with ⟨pos,cont⟩
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with n | m
    · change Pr{let z ← (((fun a => (a,st)) <$> (liftM (unifSpec.query n) : ProbComp _)) >>= _)}[_] ≤ _
      erw [bind_map_left]
      apply prEvent_bind_le_of_forall_le
      intro a
      exact ih a bound (by simpa using cont a) st safe
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (by simpa using pos))
      have step := signingZero_step ip gv x m st safe
      refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => HasZero z.2) _
        (ε := (b : ℝ≥0∞) / Fintype.card F) (fun z _ hz => ih z.1 b (by simpa using cont z.1) z.2 hz)).trans ?_
      calc _ ≤ (Fintype.card F : ℝ≥0∞)⁻¹ + (b : ℝ≥0∞) / Fintype.card F := add_le_add step le_rfl
        _ = _ := by simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, add_mul, one_mul, add_comm]

end Agm.Bbs
