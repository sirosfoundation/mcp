-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestNativeFixed

/-! # Why the original digest cover must be enlarged for extraction

An old raw derivation query is stable in the separate-root run. The tuple
translation can resolve the same address to a newly recorded row after a
binding root happens to match a prequery. An adversary can thereby reach a
message during extraction that the original separate-root program never
returned. Covering the original digest accesses does not by itself certify
the fully lazy digest experiment for the actual replay schedule. -/

namespace DeviceBinding.DigestReplayCoverage

open OracleComp OracleSpec Socket Socket.Derived

private abbrev Spec := TwoSpec Bool Bool Unit Bool

/-- The selected message changes only if the raw derivation address returns a
second answer after the root lookup. -/
def selectMessage : OracleComp Spec Bool := do
  let before ← Spec.query (.inr (false, ()))
  let _ ← Spec.query (.inl (.inr true))
  let after ← Spec.query (.inr (false, ()))
  pure (before != after)

/-- The original separate-root experiment always selects `false`. -/
theorem original_never_selects_replay_message :
    true ∉ support (Prod.fst <$> (simulateQ twoImpl selectMessage).run (fun _ => none, fun _ => none)) := by
  unfold selectMessage
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, twoImpl_run_deriv, twoImpl_run_root,
    simulateQ_pure, StateT.run_pure, map_bind, map_pure, bind_assoc, pure_bind]
  rw [roStep_run_fresh (false, ()) _ rfl]
  simp only [bind_map_left]
  intro h
  obtain ⟨before, _, hb⟩ := (mem_support_bind_iff _ _ _).mp h
  obtain ⟨row, _, hr⟩ := (mem_support_bind_iff _ _ _).mp hb
  rw [roStep_run_cached _ _ (Function.update_self (false, ()) (some before) (fun _ => none))] at hr
  simp at hr

/-- The per-root table used by the replay translation can select `true`. -/
theorem translated_can_select_replay_message :
    true ∈ support (Prod.fst <$> (simulateQ hB selectMessage).run BState.init) := by
  unfold selectMessage
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, simulateQ_pure,
    StateT.run_pure, map_pure]
  let initial : BState Bool Bool Unit Bool := BState.init
  have hd : (hB (.inr (false, ()))).run initial =
      (do let v ← $ᵗ Bool; pure (v, initial.deriv false () v
        (Function.update initial.s₂ (false, ()) (some v)))) := by
    rfl
  change true ∈ support ((hB (.inr (false, ()))).run initial >>= _)
  rw [hd, bind_assoc]
  refine (mem_support_bind_iff _ _ _).2 ⟨false, ?_, ?_⟩
  · simp
  · simp only [pure_bind]
    let st : BState Bool Bool Unit Bool := initial.deriv false () false
      (Function.update initial.s₂ (false, ()) (some false))
    change true ∈ support ((hB (.inl (.inr true))).run st >>= _)
    have he : st.T true = none := rfl
    simp only [hB, StateT.run_mk, he, bind_assoc, pure_bind]
    refine (mem_support_bind_iff _ _ _).2 ⟨(false, fun _ => true), ?_, ?_⟩
    · simp
    · have hf : (hB (.inr (false, ()))).run (st.fresh true false (fun _ => true)) =
          pure (true, (st.fresh true false (fun _ => true)).see false) := by
        simp [hB, BState.fresh, StateT.run_mk]
      change true ∈ support ((hB (.inr (false, ()))).run (st.fresh true false (fun _ => true)) >>= _)
      rw [hf]
      simp

/-- The extra message is in support under the ordinary composed tuple handler
used to analyze the translation. -/
theorem tuple_can_select_replay_message :
    true ∈ support (Prod.fst <$> (simulateQ compImpl selectMessage).run (projB BState.init)) := by
  have h := map_run_simulateQ_eq_of_query_map_eq hB compImpl projB hB_proj selectMessage BState.init
  have h' := congrArg (fun r => Prod.fst <$> r) h
  simp only [Functor.map_map] at h'
  rw [← h']
  exact translated_can_select_replay_message

end DeviceBinding.DigestReplayCoverage
