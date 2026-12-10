-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningTable

/-! # Exact lazy-table transport through tagged replay addresses -/

namespace DeviceBinding.AnonymousEnrollment.ReplayTable
open OracleComp OracleSpec Signing.Table

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {Key Physical Word A : Type} [DecidableEq Key] [DecidableEq Physical]

/-- View exactly the cells whose addresses the injected client may use. -/
def pullback (encode : Key ↪ Physical) (table : Cache Physical Word) : Cache Key Word :=
  fun k => table (encode k)

omit [DecidableEq Key] [DecidableEq Physical] in
@[simp] theorem pullback_empty (encode : Key ↪ Physical) :
    pullback (Word := Word) encode (fun _ => none) = fun _ => none := rfl

theorem pullback_update (encode : Key ↪ Physical) (table : Cache Physical Word)
    (k : Key) (value : Option Word) :
    pullback encode (Function.update table (encode k) value) =
      Function.update (pullback encode table) k value := by
  funext j
  by_cases same : j = k
  · subst j
    rw [Function.update_self]
    exact Function.update_self _ _ _
  · have other := fun h => same (encode.injective h)
    simp only [pullback, Function.update_of_ne same, Function.update_of_ne other]

omit [DecidableEq Key] [DecidableEq Physical] in
/-- Pass private coins unchanged and encode every public table address. -/
def embedStep (encode : Key ↪ Physical) : QueryImpl (Spec Key Word) (OracleComp (Spec Physical Word))
  | .inl n => (Spec Physical Word).query (.inl n)
  | .inr k => (Spec Physical Word).query (.inr (encode k))

omit [DecidableEq Key] [DecidableEq Physical] in
/-- Apply the same injective encoding to every accessed address, including
addresses selected adaptively from prior replies. -/
def embedProgram (encode : Key ↪ Physical) (P : OracleComp (Spec Key Word) A) :
    OracleComp (Spec Physical Word) A :=
  simulateQ (embedStep encode) P

private theorem restrictStep (encode : Key ↪ Physical) (draw : Physical → ProbComp Word)
    (q : (Spec Key Word).Domain) (initial : Cache Physical Word) :
    (fun z => (z.1, pullback encode z.2)) <$>
      ((simulateQ (impl draw) (embedStep encode q)).run initial) =
      (impl (draw ∘ encode) q).run (pullback encode initial) := by
  cases q with
  | inl n =>
    simp only [embedStep, simulateQ_spec_query, impl, StateT.run_lift, map_bind, map_pure]
  | inr k =>
    cases cell : initial (encode k) with
    | some w =>
      have hit : pullback encode initial k = some w := cell
      simp only [embedStep, simulateQ_spec_query, impl, StateT.run, cell, hit, map_pure]
    | none =>
      have miss : pullback encode initial k = none := cell
      simp only [embedStep, simulateQ_spec_query, impl, StateT.run, cell, miss, Functor.map_map, Function.comp_def]
      change (fun w => (w, pullback encode (Function.update initial (encode k) (some w)))) <$> draw (encode k) =
        (fun w => (w, Function.update (pullback encode initial) k (some w))) <$> draw (encode k)
      simp only [pullback_update]

/-- The encoded adaptive run has exactly the same result and accessible
table as the original run started on the pulled-back physical table.
This keeps cache hits and physical draws on misses in their original order. -/
theorem embedProgram_run_state (encode : Key ↪ Physical) (draw : Physical → ProbComp Word)
    (P : OracleComp (Spec Key Word) A) (initial : Cache Physical Word) :
    (fun z => (z.1, pullback encode z.2)) <$>
      ((simulateQ (impl draw) (embedProgram encode P)).run initial) =
    (simulateQ (impl (draw ∘ encode)) P).run (pullback encode initial) := by
  induction P using OracleComp.inductionOn generalizing initial with
  | pure _ => simp [embedProgram]
  | query_bind q cont ih =>
    simp only [embedProgram, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at ih ⊢
    rw [← restrictStep encode draw q initial, bind_map_left]
    exact bind_congr fun out => ih out.1 out.2

/-- In particular, if the physical SHA table starts empty and draws
independently and uniformly, the tagged virtual table does too. -/
theorem embedProgram_uniform_run [SampleableType Word] (encode : Key ↪ Physical)
    (P : OracleComp (Spec Key Word) A) :
    run (fun _ => $ᵗ Word) (embedProgram encode P) (fun _ => none) =
      run (fun _ => $ᵗ Word) P (fun _ => none) := by
  have law := congrArg (fun p => Prod.fst <$> p)
    (embedProgram_run_state encode (fun _ => $ᵗ Word) P (fun _ => none))
  simpa only [run, pullback_empty, Functor.map_map, Function.comp_def] using law

omit [DecidableEq Key] in
/-- Tag zero stores the original public table. -/
def baseTag : Key ↪ Nat × Key where
  toFun k := (0, k)
  inj' := by intro a b h; exact congrArg Prod.snd h

/-- On one trial, use its disjoint tag for the selected cell. Every other
query uses the original phase's tag, even on a newly reached address. -/
def trialTag (trial : Nat) (selected : Key) : Key ↪ Nat × Key where
  toFun k := (if k = selected then trial + 1 else 0, k)
  inj' := by intro a b h; exact congrArg Prod.snd h

/-- A trial's view is the original table with precisely its selected cell
replaced by the corresponding trial-tagged cell. -/
theorem trialTag_table (trial : Nat) (selected : Key) (table : Cache (Nat × Key) Word) :
    pullback (trialTag trial selected) table =
      Function.update (pullback baseTag table) selected (table (trial + 1, selected)) := by
  funext k
  change table (if k = selected then trial + 1 else 0, k) =
    Function.update (fun j => table (0, j)) selected (table (trial + 1, selected)) k
  by_cases same : k = selected <;> simp [same]

end DeviceBinding.AnonymousEnrollment.ReplayTable
