-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkRegisteredCounting
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery
import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

namespace DeviceBinding.SharedShaReplay.ShakeFork

open OracleComp OracleSpec SharedShaXmd

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- Read the preselected exterior answer at a covered SHAKE byte address. -/
def exteriorShakeTable (keys : Finset ByteArray) (table : ↥keys → Prefix128) (k : ByteArray) : Prefix128 :=
  if h : k ∈ keys then table ⟨k,h⟩ else 0

private theorem uniform_restriction {D K : Type} [Fintype D] [Fintype K] [DecidableEq D]
    (i : K → D) (inj : Function.Injective i) :
    (fun f : D → Prefix128 => f ∘ i) <$> ($ᵗ (D → Prefix128)) =ᵈ ($ᵗ (K → Prefix128)) := by
  classical
  let Missing := {d : D // d ∉ Set.range i}
  let assemble := fun (z : (K → Prefix128) × (Missing → Prefix128)) (d : D) =>
    if h : d ∈ Set.range i then z.1 h.choose else z.2 ⟨d,h⟩
  have at_i (z) (k : K) : assemble z (i k) = z.1 k := by
    have mem : i k ∈ Set.range i := ⟨k,rfl⟩
    simp only [assemble, mem, dite_true]
    exact congrArg z.1 (inj mem.choose_spec)
  let e : (D → Prefix128) ≃ (K → Prefix128) × (Missing → Prefix128) := {
    toFun := fun f => (f ∘ i, fun d => f d.val)
    invFun := assemble
    left_inv := by
      intro f
      funext d
      by_cases h : d ∈ Set.range i
      · obtain ⟨k,rfl⟩ := h
        exact at_i _ _
      · simp only [assemble, h, dite_false]
    right_inv := by
      intro z
      apply Prod.ext
      · funext k
        exact at_i _ _
      · funext d
        simp only [assemble, d.property, dite_false]
        rfl }
  let _ : Fintype Missing := Fintype.ofFinite Missing
  exact uniform_projection_of_equiv e

private def shakeSource {keys : Finset ByteArray} (k : ↥keys) : BindingDigest ⊕ ↥keys :=
  match ShakeProjection.readAddress k.val with
  | some d => .inl d
  | none => .inr k

private theorem shakeSource_injective (keys : Finset ByteArray) :
    Function.Injective (shakeSource (keys := keys)) := by
  let recover := fun s : BindingDigest ⊕ ↥keys => s.elim ShakeProjection.address Subtype.val
  have back (k : ↥keys) : recover (shakeSource k) = k.val := by
    unfold shakeSource
    cases h : ShakeProjection.readAddress k.val with
    | none => rfl
    | some d => exact ((ShakeProjection.readAddress_spec _ _).mp h).symm
  intro k j eq
  exact Subtype.ext ((back k).symm.trans ((congrArg recover eq).trans (back j)))

private def shakeTableEquiv (keys : Finset ByteArray) :
    (DigestWords × (↥keys → Prefix128)) ≃ (BindingDigest ⊕ ↥keys → Prefix128) where
  toFun := fun z => Sum.elim z.1 z.2
  invFun := fun f => (f ∘ Sum.inl, f ∘ Sum.inr)
  left_inv := fun _ => rfl
  right_inv := by intro f; funext s; cases s <;> rfl

/-- Sample the registered SHAKE prefixes and covered exterior byte answers
independently. Their union has exactly the uniform function law on the
whole finite raw footprint. -/
theorem exteriorShakeTable_uniform (keys : Finset ByteArray) :
    (fun z : DigestWords × (↥keys → Prefix128) =>
      fun k : ↥keys => joinedShake (exteriorShakeTable keys z.2) z.1 k.val) <$>
        ($ᵗ (DigestWords × (↥keys → Prefix128))) =ᵈ ($ᵗ (↥keys → Prefix128)) := by
  let e := shakeTableEquiv keys
  have uniform := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).map
    (fun f : BindingDigest ⊕ ↥keys → Prefix128 => f ∘ shakeSource)
  rw [Functor.map_map] at uniform
  refine EvalDistEq.trans ?_ (uniform.trans (uniform_restriction _ (shakeSource_injective keys)))
  have same (z : DigestWords × (↥keys → Prefix128)) (k : ↥keys) :
      joinedShake (exteriorShakeTable keys z.2) z.1 k.val = e z (shakeSource k) := by
    change joinedShake (exteriorShakeTable keys z.2) z.1 k.val = Sum.elim z.1 z.2 (shakeSource k)
    cases routed : ShakeProjection.readAddress k.val with
    | none => simp [joinedShake, shakeSource, routed, exteriorShakeTable, k.property]
    | some d => simp [joinedShake, shakeSource, routed]
  simp only [Function.comp_def, same]
  exact EvalDistEq.rfl

/-- For any adaptive raw SHAKE reader covered by the footprint, the split
presample gives exactly the output law of the empty-cache lazy oracle. -/
theorem exteriorShakeTable_lazy {A : Type} (P : OracleComp (ByteArray →ₒ Prefix128) A)
    (keys : Finset ByteArray) (covered : AllQueriesSatisfy P (· ∈ keys)) :
    (fun z : DigestWords × (↥keys → Prefix128) =>
        evalWithAnswerFn (QueryImpl.ofFn (joinedShake (exteriorShakeTable keys z.2) z.1)) P) <$>
      ($ᵗ (DigestWords × (↥keys → Prefix128))) =ᵈ (simulateQ randomOracle P).run' ∅ := by
  classical
  let small := restrictQueries keys P covered
  let evaluate := fun f : ↥keys → Prefix128 => evalWithAnswerFn (QueryImpl.ofFn f) small
  have law (z : DigestWords × (↥keys → Prefix128)) :
      evaluate (fun k : ↥keys => joinedShake (exteriorShakeTable keys z.2) z.1 k.val) =
        evalWithAnswerFn (QueryImpl.ofFn (joinedShake (exteriorShakeTable keys z.2) z.1)) P :=
    evalWithAnswerFn_restrictQueries keys P covered _
  have joined := (exteriorShakeTable_uniform keys).map evaluate
  rw [Functor.map_map] at joined
  have lhs : (fun z : DigestWords × (↥keys → Prefix128) =>
      evalWithAnswerFn (QueryImpl.ofFn (joinedShake (exteriorShakeTable keys z.2) z.1)) P) =
      (evaluate ∘ fun z => fun k : ↥keys => joinedShake (exteriorShakeTable keys z.2) z.1 k.val) :=
    funext fun z => (law z).symm
  rw [lhs]
  refine joined.trans ?_
  have restricted : (simulateQ randomOracle small).run' ∅ = (simulateQ randomOracle P).run' ∅ :=
    randomOracle_restrictQueries keys P covered ∅
  rw [← restricted]
  let : MeasurableSpace A := ⊤
  apply EvalDistEq.symm
  apply EvalDistEq.of_evalDist_eq
  simpa only [evaluate, map_eq_bind_pure_comp, Function.comp_def] using
    evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable small

/-- The same law in experiment order, with the finite exterior table drawn
before the registered SHAKE prefixes. -/
theorem exteriorShakeTable_lazy_exterior_first {A : Type} (P : OracleComp (ByteArray →ₒ Prefix128) A)
    (keys : Finset ByteArray) (covered : AllQueriesSatisfy P (· ∈ keys)) :
    (($ᵗ (↥keys → Prefix128)) >>= fun ext =>
      (fun words => evalWithAnswerFn (QueryImpl.ofFn (joinedShake (exteriorShakeTable keys ext) words)) P) <$>
        ($ᵗ DigestWords)) =ᵈ (simulateQ randomOracle P).run' ∅ := by
  let run (ext : ↥keys → Prefix128) (words : DigestWords) : ProbComp A :=
    pure (evalWithAnswerFn (QueryImpl.ofFn (joinedShake (exteriorShakeTable keys ext) words)) P)
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ run).trans ?_
  simpa only [SampleableType.uniformSample_prod_eq_bind DigestWords (↥keys → Prefix128),
    map_bind, map_pure, run] using exteriorShakeTable_lazy P keys covered

end DeviceBinding.SharedShaReplay.ShakeFork
