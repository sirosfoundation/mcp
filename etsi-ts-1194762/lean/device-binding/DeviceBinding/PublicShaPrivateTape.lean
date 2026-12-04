-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryBbsSeeds

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer Rewinding

private theorem fixed_agree {A : Type} (P : OracleComp Raw A) (keys : List ByteArray)
    (reachable : IsQueryBoundP P (fun t => Signing.Table.outside keys t = true) 0)
    (f g : ByteArray → BindingDigest) (same : ∀ k ∈ keys, f k = g k) :
    simulateQ (Signing.Table.fixed f) P = simulateQ (Signing.Table.fixed g) P := by
  induction P using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at reachable
    have skip := reachable.1.resolve_right (by omega)
    have rest := reachable.2
    cases t with
    | inl n =>
      simp only [simulateQ_bind, simulateQ_spec_query, Signing.Table.fixed]
      exact bind_congr fun w => ih _ (by simpa [Signing.Table.outside] using rest w)
    | inr k =>
      have hk : k ∈ keys := by simpa [Signing.Table.outside] using skip
      simp only [simulateQ_bind, simulateQ_spec_query, Signing.Table.fixed, pure_bind, same _ hk]
      exact ih _ (by simpa [Signing.Table.outside,hk] using rest (g k))

/-- The private client is sampled before any choice of outside SHA table. Its law works
simultaneously for every finite family of public tables, including all the counterfactual
tables used by the registered search. Its raw query budget is inherited unchanged. -/
theorem independent_private_client {A : Type} (P : OracleComp Raw A) (q : Nat)
    (budget : IsQueryBoundP P rawShaQuery q) :
    ∃ draw : ProbComp (OracleComp RawSHA A),
      (∀ client ∈ support draw, IsQueryBoundP client (fun _ => True) q) ∧
      ∀ {K : Type} [Fintype K] (tables : K → ByteArray → BindingDigest),
        (fun client k => run client (tables k)) <$> draw =ᵈ
          fixedTape.eagerTable (fun k => simulateQ (Signing.Table.fixed (tables k)) P) := by
  classical
  obtain ⟨keys, reachable⟩ := Signing.Table.finiteKeys P
  let Address := ↥keys.toFinset
  let Family := Address → BindingDigest
  let extend := fun (t : Family) (k : ByteArray) => if h : k ∈ keys.toFinset then t ⟨k,h⟩ else 0
  let restrict := fun (t : ByteArray → BindingDigest) (k : Address) => t k.val
  have restrict_law (t : ByteArray → BindingDigest) :
      simulateQ (Signing.Table.fixed (extend (restrict t))) P = simulateQ (Signing.Table.fixed t) P := by
    apply fixed_agree P keys reachable
    intro k hk
    simp [extend,restrict,hk]
  let family := fun t : Family => simulateQ (Signing.Table.fixed (extend t)) P
  let prior := fixedTape.eagerTable family
  have represents (F : Family → A) (hF : F ∈ support prior) :
      ∃ s : TapeState, ∀ t, run (onTape P s) t = F (restrict t) := by
    obtain ⟨w, hw⟩ := eagerTable_fixedEnvironment family F hF
    refine ⟨(w, fixedTape.begin), fun t => ?_⟩
    rw [onTape_exact]
    have h := hw (restrict t)
    dsimp only [family] at h
    rwa [restrict_law] at h
  let client := fun F => if h : F ∈ support prior then onTape P (represents F h).choose
    else onTape P (default : TapeState)
  refine ⟨client <$> prior, ?_, ?_⟩
  · intro c hc
    rw [support_map] at hc
    obtain ⟨F,hF,rfl⟩ := hc
    simp only [client,hF, dite_true]
    exact onTape_budget P _ q budget
  · intro K inst tables
    let pick := fun k => restrict (tables k)
    have restricted := EagerRestrict.eagerTable_comp family pick
    have fr : family ∘ pick = fun k => simulateQ (Signing.Table.fixed (tables k)) P :=
      funext fun k => restrict_law (tables k)
    rw [fr] at restricted
    refine EvalDistEq.trans ?_ restricted
    rw [Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    apply EvalDistEq.bind_congr_of_support
    intro F hF
    have eq : (fun k => run (client F) (tables k)) = F ∘ pick := by
      funext k
      simp only [Function.comp_apply,client,hF,dite_true]
      exact (represents F hF).choose_spec (tables k)
    change pure (fun k => run (client F) (tables k)) =ᵈ pure (F ∘ pick)
    rw [eq]

set_option maxHeartbeats 1500000 in
/-- The registered signed family can draw its bounded deterministic client before the
outside SHA function is selected. All seed-table and world replays use that same client. -/
theorem jointOutputs_independent_client {limbs reps q : Nat} {A : Type}
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (P : OracleComp Client A) (log : SigningLog)
    (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q) :
    ∃ draw : ProbComp (OracleComp RawSHA (A × SigningLog)),
      (∀ client ∈ support draw, IsQueryBoundP client (fun _ => True) q) ∧
      ∀ outside : ByteArray → BindingDigest,
        (fun client (ws : World limbs reps × SeedTable) =>
          run client (sha (bbsOutside outside ws.2) ws.1)) <$> draw =ᵈ
            jointOutputs outside secret shake P log := by
  obtain ⟨draw, bound, law⟩ := independent_private_client (lowerRaw (compileMarked secret shake P log)) q
    (compileRaw_sha_budget _ _ _ _ q budget)
  refine ⟨draw, bound, fun outside => ?_⟩
  unfold jointOutputs
  exact law (fun ws : World limbs reps × SeedTable => sha (bbsOutside outside ws.2) ws.1)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
