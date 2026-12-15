-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DeviceRootProgramming
import Socket.Credential.WordReader

/-! # Candidate-by-candidate oracle client on a tagged logical device domain
A refused reply is recorded before advancing. The client cannot inspect
the external cache. Repeated addresses are queried again. -/

namespace DeviceBinding.RootProgramming.Client

open Star Socket OracleComp OracleSpec
variable {X Key Answer Proof : Type}

abbrev Evidence (K A P : Type) := List (K × A) × Option P

def call (X : Type) : List (Candidate Key Answer Proof) →
    OracleComp (ProverSpec (X ⊕ Key) Answer) (Evidence Key Answer Proof)
  | [] => pure ([], none)
  | c :: tail => do
    let a ← (ProverSpec (X ⊕ Key) Answer).query (.inr (.inr c.key))
    match c.respond a with
    | none => (fun t => ((c.key,a) :: t.1,t.2)) <$> call X tail
    | some out => pure ([(c.key,a)],some out)

theorem calls (cs : List (Candidate Key Answer Proof)) :
    IsQueryBoundP (call X cs) (· matches .inr _) cs.length := by
  induction cs with
  | nil => exact isQueryBoundP_pure _ _ 0
  | cons c tail ih =>
    simp only [call,isQueryBoundP_query_bind_iff,List.length_cons]
    refine ⟨by simp,fun a => ?_⟩
    cases c.respond a with
    | none => simpa only [isQueryBoundP_map_iff,Nat.add_sub_cancel,ite_true] using ih
    | some out => exact isQueryBoundP_pure _ _ _

variable [DecidableEq Key] [DecidableEq (X ⊕ Key)] [SampleableType Answer]

def combine (cache : Cache (X ⊕ Key) Answer) (r : Result Key Answer Proof) :
    Evidence Key Answer Proof × Cache (X ⊕ Key) Answer :=
  ((r.entered,r.selected),Sum.elim (cache ∘ Sum.inl) r.cache)

def lookup {D : Type} (cache : Cache D Answer) (key : D) : ProbComp Answer :=
  match cache key with
  | none => $ᵗ Answer
  | some a => pure a

omit [DecidableEq Key] in
theorem step (h : Key) (cache : Cache (X ⊕ Key) Answer) :
    (roStep (.inr h)).run cache = (do
      let a ← lookup (cache ∘ Sum.inr) h
      pure (a, Function.update cache (.inr h) (some a))) := by
  unfold lookup
  simp only [Function.comp_apply]
  cases hc : cache (.inr h) with
  | none =>
    rw [roStep_run_fresh _ _ hc]
    simp only [map_eq_bind_pure_comp,Function.comp_def]
  | some a =>
    rw [Derived.roStep_run_cached _ _ hc]
    have eq : Function.update cache (.inr h) (some a) = cache :=
      Function.update_eq_self_iff.mpr hc.symm
    rw [pure_bind,eq]

theorem lazyStep (c : Candidate Key Answer Proof) (tail : List (Candidate Key Answer Proof))
    (cache : Cache Key Answer) :
    lazy (c :: tail) cache = (do
      let a ← lookup cache c.key
      let next := Function.update cache c.key (some a)
      match c.respond a with
      | none => extend c a <$> lazy tail next
      | some p => pure ⟨next, [(c.key,a)], some p⟩) := by
  rw [lazy]
  unfold lookup
  cases cache c.key <;> rfl

end DeviceBinding.RootProgramming.Client
