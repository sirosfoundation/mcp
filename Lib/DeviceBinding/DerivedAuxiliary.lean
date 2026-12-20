-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ChallengeBridge
import DeviceBinding.DerivedQueryBound
import Socket.Proofs.Derived.Ver

/-! # Stateful auxiliary ports for the ideal derived-oracle bridge

Auxiliary calls run a single stateful handler. Its independent private choices
can be interpreted as coins while the special root and derivation calls remain
in the prover. The output retains the entire auxiliary state, including logs.
-/

namespace DeviceBinding.DerivedAuxiliary

open OracleComp OracleSpec ENNReal Socket

/-- Select one of the source's base ports while excluding auxiliary queries. -/
def baseCost {B U : Type} (count : B → Bool) : B ⊕ U → Bool
  | .inl t => count t
  | .inr _ => false

section Interpret

variable {B U S T Out : Type} {base : OracleSpec B} {aux : OracleSpec U}
variable [MonadLiftT (OracleQuery unifSpec) (OracleQuery base)]

/-- Interpret the auxiliary port locally. Base queries do not touch its state. -/
def inlineImpl (handler : QueryImpl aux (StateT S ProbComp)) :
    QueryImpl (base + aux) (StateT S (OracleComp base))
  | .inl t => StateT.lift (base.query t)
  | .inr t => fun st => liftComp ((handler t).run st) base

/-- The locally interpreted prover exposes the actual auxiliary state to the score. -/
def inline (handler : QueryImpl aux (StateT S ProbComp))
    (p : OracleComp (base + aux) Out) (st : S) : OracleComp base (Out × S) :=
  (simulateQ (inlineImpl handler) p).run st

/-- The independent oracle handlers share neither cache nor state. -/
def separateImpl (handler : QueryImpl base (StateT T ProbComp))
    (extra : QueryImpl aux (StateT S ProbComp)) :
    QueryImpl (base + aux) (StateT (S × T) ProbComp)
  | .inl t => fun st => (fun z => (z.1, st.1, z.2)) <$> (handler t).run st.2
  | .inr t => fun st => (fun z => (z.1, z.2, st.2)) <$> (extra t).run st.1

/-- The stateful two-handler evaluation is exactly the locally interpreted
program followed by the base handler. The statement exposes both final caches. -/
theorem inline_run (handler : QueryImpl base (StateT T ProbComp))
    (hcoins : ∀ {A : Type} (pc : ProbComp A) (st : T),
      (simulateQ handler (liftComp pc base)).run st = (fun z => (z, st)) <$> pc)
    (extra : QueryImpl aux (StateT S ProbComp)) (p : OracleComp (base + aux) Out)
    (auxState : S) (baseState : T) :
    (simulateQ handler (inline extra p auxState)).run baseState =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (separateImpl handler extra) p).run (auxState, baseState) := by
  refine simulateQ_StateT_StateT_compose (inlineImpl extra) handler (separateImpl handler extra)
    ?_ p auxState baseState
  intro q s t
  cases q with
  | inl b =>
      rw [inlineImpl, StateT.run_lift, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
      simp only [simulateQ_pure, StateT.run_pure]
      simp only [separateImpl, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rfl
  | inr a =>
      change (simulateQ handler (liftComp ((extra a).run s) base)).run t = _
      rw [hcoins]
      simp [separateImpl, Functor.map_map]

end Interpret

section Derived

variable {H Root Index Word U S Out : Type} {aux : OracleSpec U}
variable [DecidableEq H] [DecidableEq Root] [DecidableEq Index] [Fintype Root] [Fintype Index]
variable [SampleableType Root] [SampleableType Word] [Inhabited Word]

abbrev Source (H Root Index Word : Type) {U : Type} (aux : OracleSpec U) :=
  TwoSpec H Root Index Word + aux

abbrev Target (H Root Index Word : Type) {U : Type} (aux : OracleSpec U) :=
  TupleSpec H Root Index Word + aux

/-- Run the separate ideal root and derivation caches together with the actual
independent auxiliary handler. -/
def separateDerived (handler : QueryImpl aux (StateT S ProbComp)) :=
  separateImpl (twoImpl (H := H) (Root := Root) (I := Index) (SubI := Word)) handler

omit [Fintype Root] [Fintype Index] [Inhabited Word] in
private theorem twoImpl_coins {A : Type} (draw : ProbComp A)
    (st : Cache H Root × Cache (Root × Index) Word) :
    (simulateQ twoImpl (liftComp draw (TwoSpec H Root Index Word))).run st =
      (fun z => (z, st)) <$> draw := by
  induction draw using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
      rw [liftComp_bind]
      change (simulateQ twoImpl
        (liftM ((TwoSpec H Root Index Word).query (.inl (.inl n))) >>= fun coin =>
          liftComp (next coin) (TwoSpec H Root Index Word))).run st = _
      rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, Socket.Derived.twoImpl_run_coin]
      simp only [bind_assoc, pure_bind, map_bind]
      exact bind_congr fun coin => ih coin

omit [Fintype Root] [Fintype Index] [Inhabited Word] in
theorem inlineDerived_run (handler : QueryImpl aux (StateT S ProbComp))
    (p : OracleComp (Source H Root Index Word aux) Out)
    (start : S) (baseState : Cache H Root × Cache (Root × Index) Word) :
    (simulateQ twoImpl (inline handler p start)).run baseState =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (separateDerived handler) p).run (start, baseState) :=
  inline_run twoImpl twoImpl_coins handler p start baseState

def rootCost : ((ℕ ⊕ H) ⊕ (Root × Index)) → Bool
  | .inl (.inr _) => true
  | _ => false

def derivationCost : ((ℕ ⊕ H) ⊕ (Root × Index)) → Bool := Sum.isRight

omit [DecidableEq H] [DecidableEq Root] [DecidableEq Index] [Fintype Root] [Fintype Index]
  [SampleableType Root] [SampleableType Word] [Inhabited Word] in
private theorem twoLiftCoin_budget {A : Type} (pc : ProbComp A)
    (count : ((ℕ ⊕ H) ⊕ (Root × Index)) → Bool)
    (hc : ∀ n, count (.inl (.inl n)) = false) :
    IsQueryBoundP (liftComp pc (TwoSpec H Root Index Word)) (fun t => count t = true) 0 := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
      rw [liftComp_bind]
      change IsQueryBoundP
        (liftM (OracleSpec.query (spec := TwoSpec H Root Index Word) (.inl (.inl n))) >>= fun coin =>
          liftComp (next coin) (TwoSpec H Root Index Word)) _ 0
      rw [isQueryBoundP_query_bind_iff]
      constructor
      · simp [hc]
      · intro coin
        change Fin (n + 1) at coin
        simpa only [hc, Bool.false_eq_true, ite_false] using ih coin

omit [DecidableEq H] [DecidableEq Root] [DecidableEq Index] [Fintype Root] [Fintype Index]
  [SampleableType Root] [SampleableType Word] [Inhabited Word] in
/-- Each locally interpreted auxiliary query uses private coins and no base call. -/
theorem inlineDerived_budget (handler : QueryImpl aux (StateT S ProbComp))
    (p : OracleComp (Source H Root Index Word aux) Out) (start : S)
    (count : ((ℕ ⊕ H) ⊕ (Root × Index)) → Bool)
    (hc : ∀ n, count (.inl (.inl n)) = false) (q : ℕ)
    (hq : IsQueryBoundP p (fun t => baseCost count t = true) q) :
    IsQueryBoundP (inline handler p start) (fun t => count t = true) q := by
  apply IsQueryBoundP.simulateQ_run_StateT_of_step hq
  intro t st
  cases t with
  | inl t =>
      change IsQueryBoundP ((inlineImpl handler (.inl t)).run st) (fun u => count u = true)
        (if count t = true then 1 else 0)
      rw [inlineImpl, StateT.run_lift]
      by_cases ht : count t = true
      · simp only [ht, ite_true]
        exact isQueryBoundP_bind (m := 0)
          ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
          (fun _ _ => isQueryBoundP_pure _ _ 0)
      · simp only [ht]
        exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (fun h => (ht h).elim))
          (fun _ _ => isQueryBoundP_pure _ _ 0)
  | inr t =>
      exact twoLiftCoin_budget ((handler t).run st) count hc

/-- The prover and the verifier share the separate caches. The verifier
uses the actual original auxiliary state to choose its root keys. -/
noncomputable def originalExperiment (keys : Out × S → List H)
    (handler : QueryImpl aux (StateT S ProbComp))
    (p : OracleComp (Source H Root Index Word aux) Out) (start : S) :
    ProbComp ((Out × S) × List (Root × (Index → Word))) := do
  let z ← (simulateQ (separateDerived handler) p).run (start, (fun _ => none), (fun _ => none))
  let v ← (simulateQ twoImpl ((keys (z.1, z.2.1)).mapM
    (Socket.Derived.verBody (I := Index) (SubI := Word)))).run z.2.2
  pure ((z.1, z.2.1), v.1)

omit [Fintype Root] in
theorem originalExperiment_eq (keys : Out × S → List H)
    (handler : QueryImpl aux (StateT S ProbComp))
    (p : OracleComp (Source H Root Index Word aux) Out) (start : S) :
    originalExperiment keys handler p start = twoExp keys (inline handler p start) := by
  rw [Socket.Derived.twoExp_eq]
  unfold originalExperiment Socket.Derived.withVer
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_bind, map_pure]
  rw [inlineDerived_run, bind_map_left]

/-- Stateful auxiliary ports preserve the full original log in the
derived challenge comparison and add no term to its collision bound. -/
theorem auxiliaryDerivedBridge (keys : Out × S → List H)
    (handler : QueryImpl aux (StateT S ProbComp))
    (p : OracleComp (Source H Root Index Word aux) Out) (start : S)
    (qH qG n : ℕ)
    (hr : IsQueryBoundP p (fun t => baseCost rootCost t = true) qH)
    (hd : IsQueryBoundP p (fun t => baseCost derivationCost t = true) qG)
    (hn : ∀ o, (keys o).length ≤ n) :
    letI : MeasurableSpace ((Out × S) × List (Root × (Index → Word))) := ⊤
    measureETVDist (originalExperiment keys handler p start)
      (tupleExp keys (inline handler p start)) ≤
      ((qH + n) * (qH + n + qG) : ℝ≥0∞) / Fintype.card Root := by
  rw [originalExperiment_eq]
  refine Socket.derivedBridge keys _ qH qG n ?_ ?_ hn
  · have h := inlineDerived_budget handler p start rootCost (fun _ => rfl) qH hr
    refine (isQueryBoundP_congr_pred (p' := fun t => rootCost t = true) ?_).2 h
    rintro ((k | h) | r) <;> rfl
  · have h := inlineDerived_budget handler p start derivationCost (fun _ => rfl) qG hd
    refine (isQueryBoundP_congr_pred (p' := fun t => derivationCost t = true) ?_).2 h
    rintro ((k | h) | r) <;> rfl

end Derived
end DeviceBinding.DerivedAuxiliary
