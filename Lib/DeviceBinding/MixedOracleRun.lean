-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedOracle
import VCVio.OracleComp.SimSemantics.QueryImpl.Compose

/-! # Lazy mixed-oracle games at the ideal profile interfaces -/

open OracleComp OracleSpec

namespace DeviceBinding

set_option exponentiation.threshold 1024

variable {ScalarKey DeviceKey Device Out : Type}

abbrev NativeMixedCache (ScalarKey DeviceKey Device : Type) :=
  Socket.Cache ScalarKey FieldWord × Socket.Cache DeviceKey Device

abbrev PaddedMixedCache (ScalarKey DeviceKey Device : Type) :=
  Socket.Cache (ScalarKey ⊕ DeviceKey) (FieldWord × Device)

/-- The state of the two native interfaces reads its own coordinate at each key. -/
def projectMixedCache (c : PaddedMixedCache ScalarKey DeviceKey Device) :
    NativeMixedCache ScalarKey DeviceKey Device :=
  (fun s => (c (.inl s)).map Prod.fst, fun d => (c (.inr d)).map Prod.snd)

variable [DecidableEq ScalarKey] [DecidableEq DeviceKey] [SampleableType Device]

/-- Native scalar and device calls use separate lazy caches. The scalar reduction happens on
    both cache hits and misses. -/
def nativeMixedImpl : QueryImpl (NativeMixedSpec ScalarKey DeviceKey Device)
    (StateT (NativeMixedCache ScalarKey DeviceKey Device) ProbComp) :=
  fun t => match t with
  | .inl (.inl k) => StateT.lift (liftM (unifSpec.query k))
  | .inl (.inr s) => fun c =>
      (fun z => (bbsScalarView z.1, (z.2, c.2))) <$> (Socket.roStep s).run c.1
  | .inr d => fun c =>
      (fun z => (z.1, (c.1, z.2))) <$> (Socket.roStep d).run c.2

omit [SampleableType Device] in
private theorem projectMixedCache_update_left (c : PaddedMixedCache ScalarKey DeviceKey Device)
    (s : ScalarKey) (a : FieldWord × Device) :
    projectMixedCache (Function.update c (.inl s) (some a)) =
      (Function.update (projectMixedCache c).1 s (some a.1), (projectMixedCache c).2) := by
  apply Prod.ext
  · funext x
    by_cases h : x = s
    · subst x
      simp [projectMixedCache]
    · have h' : (Sum.inl x : ScalarKey ⊕ DeviceKey) ≠ .inl s := fun hx => h (Sum.inl.inj hx)
      simp only [projectMixedCache, Function.update_of_ne h', Function.update_of_ne h]
  · funext x
    simp [projectMixedCache]

omit [SampleableType Device] in
private theorem projectMixedCache_update_right (c : PaddedMixedCache ScalarKey DeviceKey Device)
    (d : DeviceKey) (a : FieldWord × Device) :
    projectMixedCache (Function.update c (.inr d) (some a)) =
      ((projectMixedCache c).1, Function.update (projectMixedCache c).2 d (some a.2)) := by
  apply Prod.ext
  · funext x
    simp [projectMixedCache]
  · funext x
    by_cases h : x = d
    · subst x
      simp [projectMixedCache]
    · have h' : (Sum.inr x : ScalarKey ⊕ DeviceKey) ≠ .inr d := fun hx => h (Sum.inr.inj hx)
      simp only [projectMixedCache, Function.update_of_ne h', Function.update_of_ne h]

private theorem nativeMixedImpl_projection (t : (NativeMixedSpec ScalarKey DeviceKey Device).Domain)
    (c : PaddedMixedCache ScalarKey DeviceKey Device) :
    (Prod.map id projectMixedCache <$> (simulateQ Socket.roImpl (translateMixedImpl t)).run c) =ᵈ
      ((nativeMixedImpl t).run (projectMixedCache c)) := by
  rcases t with (k | s) | d
  · simp [translateMixedImpl, nativeMixedImpl, Socket.roImpl, Functor.map_map, StateT.run_lift]
  · simp only [translateMixedImpl, nativeMixedImpl, askMixed, simulateQ_map, simulateQ_spec_query,
      Socket.roImpl, StateT.run_map]
    change _ =ᵈ ((fun z => (bbsScalarView z.1, (z.2, (projectMixedCache c).2))) <$>
      (Socket.roStep s).run (projectMixedCache c).1)
    cases h : c (.inl s) with
    | some a =>
        have h' : (projectMixedCache c).1 s = some a.1 := by simp [projectMixedCache, h]
        simp [Socket.Derived.roStep_run_cached _ _ h, Socket.Derived.roStep_run_cached _ _ h', Prod.map]
    | none =>
        have h' : (projectMixedCache c).1 s = none := by simp [projectMixedCache, h]
        simp only [Socket.roStep_run_fresh _ _ h, Socket.roStep_run_fresh _ _ h', Functor.map_map,
          Prod.map, id_eq, projectMixedCache_update_left]
        have hv := uniform_projection_of_equiv (Equiv.refl (FieldWord × Device))
        have hv' := hv.map fun w => (bbsScalarView w,
          (Function.update (projectMixedCache c).1 s (some w), (projectMixedCache c).2))
        rw [Functor.map_map] at hv'
        exact hv'
  · simp only [translateMixedImpl, nativeMixedImpl, askMixed, simulateQ_map, simulateQ_spec_query,
      Socket.roImpl, StateT.run_map]
    change _ =ᵈ ((fun z => (z.1, ((projectMixedCache c).1, z.2))) <$>
      (Socket.roStep d).run (projectMixedCache c).2)
    cases h : c (.inr d) with
    | some a =>
        have h' : (projectMixedCache c).2 d = some a.2 := by simp [projectMixedCache, h]
        simp [Socket.Derived.roStep_run_cached _ _ h, Socket.Derived.roStep_run_cached _ _ h', Prod.map]
    | none =>
        have h' : (projectMixedCache c).2 d = none := by simp [projectMixedCache, h]
        simp only [Socket.roStep_run_fresh _ _ h, Socket.roStep_run_fresh _ _ h', Functor.map_map,
          Prod.map, id_eq, projectMixedCache_update_right]
        have hv := uniform_projection_of_equiv (Equiv.prodComm FieldWord Device)
        have hv' := hv.map fun v => (v,
          ((projectMixedCache c).1, Function.update (projectMixedCache c).2 d (some v)))
        rw [Functor.map_map] at hv'
        exact hv'

/-- Any adaptive native computation has the same output law when translated into the common
oracle. The stronger statement also identifies its whole native cache, including reused replies. -/
theorem translateMixed_run (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out)
    (c : PaddedMixedCache ScalarKey DeviceKey Device) :
    (Prod.map id projectMixedCache <$> (simulateQ Socket.roImpl (translateMixed P)).run c) =ᵈ
      ((simulateQ nativeMixedImpl P).run (projectMixedCache c)) := by
  unfold translateMixed
  rw [← QueryImpl.simulateQ_compose]
  exact evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq _ _ _
    nativeMixedImpl_projection P c

/-- From fresh caches the translated prover's output and native output agree in distribution. -/
theorem translateMixed_output (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out) :
    Socket.runRO (translateMixed P) =ᵈ
      (Prod.fst <$> (simulateQ nativeMixedImpl P).run ((fun _ => none), (fun _ => none))) := by
  have h := (translateMixed_run P (fun _ => none)).map Prod.fst
  rw [Functor.map_map] at h
  exact h

end DeviceBinding
