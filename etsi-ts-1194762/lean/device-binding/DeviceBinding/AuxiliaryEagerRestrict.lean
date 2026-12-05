-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkSettledTape

/-! # Restricting an eager table along an injection

One private tape is shared by every entry of an eager table. Reading the
table only at the image of an injection `ι : K → Q` gives exactly the eager
table of the composed runs over `K`. Both sides are compared through
`attempt_eagerTable` on an algorithm that reads every entry once.
-/

namespace DeviceBinding.SharedShaReplay.EagerRestrict
open OracleComp OracleSpec Rewinding

variable {K Q α : Type}

/-- Read the reruns at `qs 0, …, qs (n-1)` in order. -/
def readFin : (n : Nat) → (Fin n → K) → OracleComp (unifSpec + rerunSpec K α) (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, qs => do
      let a ← (unifSpec + rerunSpec K α).query (.inr (qs 0))
      let rest ← readFin n (fun i => qs i.succ)
      pure (Fin.cons a rest)

/-- Read every rerun once and return the table. -/
noncomputable def readAll [Fintype K] : OracleComp (unifSpec + rerunSpec K α) (K → α) :=
  (fun v k => v (Fintype.equivFin K k)) <$> readFin (Fintype.card K) (Fintype.equivFin K).symm

/-- Forward reruns at `k` to reruns at `ι k`; coins pass through. -/
def relabel (ι : K → Q) : QueryImpl (unifSpec + rerunSpec K α) (OracleComp (unifSpec + rerunSpec Q α))
  | .inl n => (unifSpec + rerunSpec Q α).query (.inl n)
  | .inr k => (unifSpec + rerunSpec Q α).query (.inr (ι k))

theorem simulate_relabel {σ β : Type} (ι : K → Q)
    (impl : QueryImpl (unifSpec + rerunSpec Q α) (StateT σ ProbComp))
    (alg : OracleComp (unifSpec + rerunSpec K α) β) :
    simulateQ impl (simulateQ (relabel ι) alg) =
      simulateQ (fun t => match t with
        | .inl n => impl (.inl n)
        | .inr k => impl (.inr (ι k))) alg := by
  induction alg using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t next ih =>
      cases t with
      | inl n => simp [simulateQ_bind, relabel, ih]
      | inr k => simp [simulateQ_bind, relabel, ih]

theorem readFin_counted (g : K → α) : ∀ (n : Nat) (qs : Fin n → K) (c : Nat),
    (simulateQ (coins (S := Nat) + counted g) (readFin n qs)).run c = pure (fun i => g (qs i), c + n)
  | 0, qs, c => by
      simp only [readFin, simulateQ_pure, StateT.run_pure, Nat.add_zero]
      congr 2
      funext i
      exact Fin.elim0 i
  | n + 1, qs, c => by
      simp only [readFin, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, QueryImpl.add_apply_inr,
        counted, StateT.run_modify, bind_pure_comp, simulateQ_map, StateT.run_map,
        readFin_counted g n (fun i => qs i.succ), map_pure]
      congr 2
      · funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      · omega

theorem readAll_counted [Fintype K] (g : K → α) (c : Nat) :
    Prod.fst <$> (simulateQ (coins (S := Nat) + counted g) (readAll (K := K))).run c = pure g := by
  simp only [readAll, simulateQ_map, StateT.run_map, readFin_counted, map_pure, Equiv.symm_apply_apply]

/-- Restricting the eager table along an injection gives the eager table of
the restricted runs. Injectivity is not needed: every entry is read from the
same tape. -/
theorem eagerTable_comp [Fintype K] [Finite Q] (run : Q → ProbComp α) (ι : K → Q) :
    (fun G => G ∘ ι) <$> fixedTape.eagerTable run =ᵈ fixedTape.eagerTable (run ∘ ι) := by
  classical
  let alg := simulateQ (relabel (α := α) ι) (readAll (K := K))
  have big := (fixedTape.attempt_eagerTable run alg).map (fun z => z.1)
  have small := (fixedTape.attempt_eagerTable (run ∘ ι) (readAll (K := K))).map (fun z => z.1)
  have same : fixedTape.attempt run alg = fixedTape.attempt (run ∘ ι) (readAll (K := K)) := by
    unfold ResetPolicy.attempt
    rw [simulate_relabel]
    congr 3
    funext t
    cases t <;> rfl
  have left : (fun z => z.1) <$> (fixedTape.eagerTable run >>= fun f =>
      (simulateQ (coins (S := Nat) + counted f) alg).run 0) = (fun G => G ∘ ι) <$> fixedTape.eagerTable run := by
    rw [map_bind, map_eq_bind_pure_comp]
    refine bind_congr fun f => ?_
    have relab : simulateQ (coins (S := Nat) + counted f) alg =
        simulateQ (coins (S := Nat) + counted (f ∘ ι)) (readAll (K := K)) := by
      dsimp only [alg]
      rw [simulate_relabel]
      congr 1
      funext t
      cases t <;> rfl
    rw [relab]
    exact readAll_counted (f ∘ ι) 0
  have right : (fun z => z.1) <$> (fixedTape.eagerTable (run ∘ ι) >>= fun f =>
      (simulateQ (coins (S := Nat) + counted f) (readAll (K := K))).run 0) = fixedTape.eagerTable (run ∘ ι) := by
    rw [map_bind]
    conv_rhs => rw [← bind_pure (fixedTape.eagerTable (run ∘ ι))]
    exact bind_congr fun f => readAll_counted f 0
  rw [← left, ← right]
  exact (big.symm.trans (by rw [same])).trans small

end DeviceBinding.SharedShaReplay.EagerRestrict
