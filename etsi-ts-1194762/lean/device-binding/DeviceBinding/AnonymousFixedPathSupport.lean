-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousCollision

namespace DeviceBinding.Signing.Table

open OracleComp OracleSpec

/-- A fixed-table path remains in support of the lazy execution when its
answers can be drawn on misses and agree with any initial cache entries. -/
theorem support_fixed_subset_run {K V A : Type} [DecidableEq K]
    (draw : K → ProbComp V) (P : OracleComp (Spec K V) A) (table : K → V)
    (available : ∀ k, table k ∈ support (draw k)) (cache : Cache K V)
    (agrees : ∀ k v, cache k = some v → v = table k) :
    support (simulateQ (fixed table) P) ⊆ support (run draw P cache) := by
  intro out reached
  induction P using OracleComp.inductionOn generalizing cache with
  | pure a => simpa [run] using reached
  | query_bind q next ih =>
    have step : run draw ((Spec K V).query q >>= next) cache =
        (impl draw q).run cache >>= fun z => run draw (next z.1) z.2 := by
      simp only [run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at reached
    rw [step, mem_support_bind_iff]
    obtain ⟨answer, supported, tail⟩ := reached
    cases q with
    | inl n =>
      refine ⟨(answer, cache), ?_, ih answer cache agrees tail⟩
      simp only [impl, StateT.run_lift, mem_support_bind_iff]
      exact ⟨answer, supported, (mem_support_pure_iff ..).mpr rfl⟩
    | inr k =>
      have same : answer = table k := (mem_support_pure_iff ..).mp supported
      subst answer
      cases entry : cache k with
      | some v =>
        have same := agrees k v entry
        subst v
        refine ⟨(table k, cache), ?_, ih (table k) cache agrees tail⟩
        simp [impl, StateT.run, entry]
      | none =>
        let filled := Function.update cache k (some (table k))
        have stillAgrees : ∀ j v, filled j = some v → v = table j := by
          intro j v hit
          by_cases h : j = k
          · subst j
            exact (Option.some.inj (by simpa [filled] using hit)).symm
          · exact agrees j v (by simpa [filled, h] using hit)
        refine ⟨(table k, filled), ?_, ih (table k) filled stillAgrees tail⟩
        simp only [impl, StateT.run, entry, support_map, Set.mem_image]
        exact ⟨table k, available k, rfl⟩

end DeviceBinding.Signing.Table

namespace DeviceBinding.AnonymousEnrollment

open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (resolve)

private noncomputable def shaStage :
    QueryImpl MixedPublicReads (StateT SharedShaXmd.Cache (OracleComp ShakeProjection.RawShake))
  | .inl q => fun cache =>
      liftComp ((Signing.Table.impl (fun _ => $ᵗ BindingDigest) q).run cache) ShakeProjection.RawShake
  | .inr key => StateT.lift (ShakeProjection.RawShake.query (.inr key))

private theorem fixedShake_shaStage {A : Type} (P : OracleComp MixedPublicReads A)
    (shake : ByteArray → Prefix128) (cache : SharedShaXmd.Cache) :
    simulateQ (Signing.Table.fixed shake) ((simulateQ shaStage P).run cache) =
      runPublic (fixedMixedShake shake P) cache := by
  induction P using OracleComp.inductionOn generalizing cache with
  | pure a => rfl
  | query_bind q next ih =>
    simp only [fixedMixedShake, runPublic, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    cases q with
    | inl q =>
      simp only [shaStage, resolve, simulateQ_spec_query]
      change (simulateQ (Signing.Table.fixed shake)
        (liftComp ((Signing.Table.impl (fun _ => $ᵗ BindingDigest) q).run cache) ShakeProjection.RawShake) >>= _) = _
      rw [Signing.simulateQ_fixed_liftCoins]
      exact bind_congr fun z => ih z.1 z.2
    | inr key =>
      simp only [shaStage, StateT.run_lift, simulateQ_bind, simulateQ_spec_query,
        Signing.Table.fixed, simulateQ_pure, pure_bind, resolve, StateT.run_pure]
      exact ih (shake key) cache

/-- A supported execution at fixed public SHA/SHAKE tables can be followed
by the real lazy public ports, including repeated calls to the same address. -/
theorem support_fixedPublic_subset_runMixedPublic {A : Type}
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp MixedPublicReads A) (cache : SharedShaXmd.Cache)
    (agrees : ∀ key digest, cache key = some digest → digest = sha key) :
    support (fixedPublic sha shake P) ⊆ support (runMixedPublic P cache) := by
  intro out reached
  let rest := Prod.fst <$> (simulateQ shaStage P).run cache
  have shaSupport : out ∈ support (Prod.fst <$> runPublic (fixedMixedShake shake P) cache) :=
    Signing.Table.support_fixed_subset_run (fun _ => $ᵗ BindingDigest) (fixedMixedShake shake P)
      sha (fun _ => mem_support_uniformSample _) cache agrees reached
  have shakeSupport : out ∈ support (simulateQ (Signing.Table.fixed shake) rest) := by
    simpa only [rest, simulateQ_map, fixedShake_shaStage] using shaSupport
  change out ∈ support (Signing.Table.run (fun _ => $ᵗ Prefix128) rest (fun _ => none))
  exact Signing.Table.support_fixed_subset_run (fun _ => $ᵗ Prefix128) rest shake
    (fun _ => mem_support_uniformSample _) _ (by simp) shakeSupport

/-- A fixed-table witness for an event gives positive probability under the
real lazy public ports, from any consistent initial SHA cache. -/
theorem runMixedPublic_prEvent_pos_of_fixedPublic {A : Type}
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp MixedPublicReads A) (cache : SharedShaXmd.Cache)
    (agrees : ∀ key digest, cache key = some digest → digest = sha key)
    (event : A → Prop) (witness : ∃ a ∈ support (fixedPublic sha shake P), event a) :
    0 < Pr{let a ← runMixedPublic P cache}[event a] := by
  obtain ⟨out, reached, holds⟩ := witness
  exact (prEvent_pos_iff _ _).mpr ⟨out,
    support_fixedPublic_subset_runMixedPublic sha shake P cache agrees reached, holds⟩

end DeviceBinding.AnonymousEnrollment
