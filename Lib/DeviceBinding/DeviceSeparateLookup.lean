-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DeviceRootProgramming
import Socket.Proofs.Derived.Ver

/-! # Selective derivation queries against a decoded tuple oracle

A candidate reads its selection indices before deciding whether to enter the
next candidate. Only the successful candidate reads the remaining indices.
The tuple translation remembers a full fresh table at each root lookup, but
unread table fields do not affect the selective program.
-/

namespace DeviceBinding.SeparateLookup

open OracleComp OracleSpec Socket Socket.Derived

/-- The responses read at the successful candidate can depend on both sets
of indices. The selection step sees only the root and its own index list. -/
structure Plan (Key Root Index Word Item Partial Proof : Type) where
  key : Item → Key
  selectionIndices : List Index
  finishIndices : List Index
  select : Item → Root → List Word → Option Partial
  finish : Root → List Word → List Word → Partial → Proof

variable {Key Root Index Word Item Partial Proof : Type}

abbrev Shadow (Root Index Word : Type) := Cache Root (Index → Word) × Cache (Root × Index) Word
abbrev Raw (Root Index Word : Type) := Root × (Index → Word)

/-- The single tuple answer supplies the same indices as the separate calls. -/
def Plan.candidate (plan : Plan Key Root Index Word Item Partial Proof) (item : Item) :
    RootProgramming.Candidate Key (Raw Root Index Word) Proof :=
  ⟨plan.key item, fun raw =>
    let transfer := plan.selectionIndices.map raw.2
    (plan.select item raw.1 transfer).map (plan.finish raw.1 transfer (plan.finishIndices.map raw.2))⟩

/-- The selective readout records every entered address, including rejected
ones, and releases only the first successful response. -/
def drive (plan : Plan Key Root Index Word Item Partial Proof) :
    List Item → OracleComp (TwoSpec Key Root Index Word) (List Key × Option Proof)
  | [] => pure ([], none)
  | item :: tail => do
    let key := plan.key item
    let root ← (TwoSpec Key Root Index Word).query (.inl (.inr key))
    let selection ← derivs (H := Key) root plan.selectionIndices
    match plan.select item root selection with
    | none =>
      let (entered, chosen) ← drive plan tail
      pure (key :: entered, chosen)
    | some response =>
      let rest ← derivs (H := Key) root plan.finishIndices
      pure ([key], some (plan.finish root selection rest response))

/-- Replay the root-indexed records that the translated implementation keeps
for subsequent direct derivation queries. -/
def seenRows [DecidableEq Root] (shadow : Shadow Root Index Word) (entered : List (Key × Raw Root Index Word)) :
    Shadow Root Index Word :=
  (entered.foldl (fun rows x => Function.update rows x.2.1 (some x.2.2)) shadow.1, shadow.2)

private def freshOrCached {K A : Type} [SampleableType A] (cache : Cache K A) (key : K) : ProbComp A :=
  match cache key with
  | none => $ᵗ A
  | some a => pure a

private theorem lazy_cons_bind {K A P : Type} [DecidableEq K] [SampleableType A]
    (c : RootProgramming.Candidate K A P) (tail : List (RootProgramming.Candidate K A P)) (cache : Cache K A) :
    RootProgramming.lazy (c :: tail) cache = (do
      let a ← freshOrCached cache c.key
      let next := Function.update cache c.key (some a)
      match c.respond a with
      | none => RootProgramming.extend c a <$> RootProgramming.lazy tail next
      | some p => pure ⟨next, [(c.key, a)], some p⟩) := by
  rw [RootProgramming.lazy]
  unfold freshOrCached
  cases cache c.key <;> rfl

variable [DecidableEq Key] [DecidableEq Root] [DecidableEq Index] [Fintype Index]
  [SampleableType Root] [SampleableType Word] [Inhabited Word]

private theorem compImplRoot_bind (key : Key) (shadow : Shadow Root Index Word)
    (cache : Cache Key (Raw Root Index Word)) :
    (compImpl (.inl (.inr key))).run (shadow, cache) = (do
      let a ← freshOrCached cache key
      pure (a.1, ((Function.update shadow.1 a.1 (some a.2), shadow.2), Function.update cache key (some a)))) := by
  rw [compImpl_root_run]
  unfold freshOrCached
  cases hc : cache key with
  | none => rw [Socket.roStep_run_fresh _ _ hc, bind_map_left]
  | some a =>
    rw [roStep_run_cached _ _ hc]
    have he : Function.update cache key (some a) = cache := Function.update_eq_self_iff.mpr hc.symm
    simp only [pure_bind]
    rw [he]

/-- The selective two-oracle program translated to tuples has exactly the
lazy native law, including the final root-indexed derivation records. -/
theorem drive_comp (plan : Plan Key Root Index Word Item Partial Proof) (items : List Item)
    (shadow : Shadow Root Index Word) (cache : Cache Key (Raw Root Index Word)) :
    (simulateQ compImpl (drive plan items)).run (shadow, cache) =
      (fun r => ((r.entered.map Prod.fst, r.selected), (seenRows shadow r.entered, r.cache))) <$>
        RootProgramming.lazy (items.map plan.candidate) cache := by
  induction items generalizing shadow cache with
  | nil => simp [drive, RootProgramming.lazy, seenRows]
  | cons item tail ih =>
    simp only [drive, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      compImplRoot_bind, List.map_cons, lazy_cons_bind, Plan.candidate, bind_assoc, map_bind, pure_bind]
    refine bind_congr fun raw => ?_
    let key := plan.key item
    let cache' := Function.update cache key (some raw)
    let shadow' : Shadow Root Index Word := (Function.update shadow.1 raw.1 (some raw.2), shadow.2)
    let transfer := plan.selectionIndices.map raw.2
    have hShadow : shadow'.1 raw.1 = some raw.2 := by simp [shadow']
    rw [derivs_comp raw.1 raw.2 plan.selectionIndices shadow' cache' hShadow]
    simp only [pure_bind]
    cases plan.select item raw.1 transfer with
    | none =>
      simp only [Option.map_none, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
      have he := congrArg (Functor.map (fun z : (List Key × Option Proof) × (Shadow Root Index Word × Cache Key (Raw Root Index Word)) =>
        ((key :: z.1.1, z.1.2), z.2))) (ih shadow' cache')
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, RootProgramming.extend,
        List.map_cons, seenRows, List.foldl_cons] at he ⊢
      exact he
    | some response =>
      simp only [Option.map_some, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
      rw [derivs_comp raw.1 raw.2 plan.finishIndices shadow' cache' hShadow]
      simp only [pure_bind, map_pure, List.map_cons, List.map_nil, seenRows, List.foldl_cons, List.foldl_nil]
      rfl

end DeviceBinding.SeparateLookup
