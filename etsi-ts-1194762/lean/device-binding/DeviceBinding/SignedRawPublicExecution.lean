-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsPublicExecution
import DeviceBinding.PublicShaPrivateTape

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer

set_option maxRecDepth 10000

private def collectBytes : List ByteArray → Cache → OracleComp RawSHA Cache
  | [], cache => pure cache
  | k :: ks, cache =>
    match cache k with
    | some _ => collectBytes ks cache
    | none => RawSHA.query k >>= fun d => collectBytes ks (Function.update cache k (some d))

private theorem collect_presample (ks : List ByteArray) (cache : Cache) :
    runPublic (publicBbsReader (collectBytes ks cache)) cache =
      (fun c => (c,c)) <$> Signing.Table.prefill (fun _ => $ᵗ BindingDigest) ks cache := by
  induction ks generalizing cache with
  | nil => simp [collectBytes,publicBbsReader,runPublic,Signing.Table.prefill,simulateQ_pure,StateT.run_pure]
  | cons k ks ih =>
    cases h : cache k with
    | some d => simpa only [collectBytes,Signing.Table.prefill,h] using ih cache
    | none =>
      have step : ((Signing.Table.impl (fun _ : ByteArray => $ᵗ BindingDigest) (.inr k)).run cache) =
          (fun v => (v,Function.update cache k (some v))) <$> ($ᵗ BindingDigest) := by
        simp only [Signing.Table.impl,StateT.run,h]
        rfl
      simp only [collectBytes,Signing.Table.prefill,h,publicBbsReader,simulateQ_bind,simulateQ_spec_query,
        raw,runPublic,StateT.run_bind,step,map_bind,bind_map_left]
      exact bind_congr fun d => ih (Function.update cache k (some d))

private theorem collect_bytes_agree (ks : List ByteArray) (cache : Cache) (f : ByteArray → BindingDigest)
    (agrees : ∀ k d, cache k = some d → d = f k) :
    ∀ x, x ∈ ks ∨ cache x = some (f x) → run (collectBytes ks cache) f x = some (f x) := by
  induction ks generalizing cache with
  | nil =>
    intro x h
    exact h.resolve_left (by simp)
  | cons k ks ih =>
    intro x hx
    cases h : cache k with
    | some d =>
      simp only [collectBytes,h]
      apply ih cache agrees x
      rcases hx with first | cached
      · rcases List.mem_cons.mp first with rfl | inTail
        · exact Or.inr ((agrees _ _ h) ▸ h)
        · exact Or.inl inTail
      · exact Or.inr cached
    | none =>
      simp only [collectBytes,h,run,simulateQ_bind,simulateQ_spec_query]
      have next : ∀ key d, Function.update cache k (some (f k)) key = some d → d = f key := by
        intro key d found
        by_cases eq : key = k
        · subst key
          simpa using found.symm
        · exact agrees key d (by simpa [Function.update_of_ne eq] using found)
      apply ih _ next x
      rcases hx with first | cached
      · rcases List.mem_cons.mp first with rfl | inTail
        · exact Or.inr (by simp)
        · exact Or.inl inTail
      · by_cases eq : x = k
        · subst x; exact Or.inr (by simp)
        · exact Or.inr (by simpa [Function.update_of_ne eq] using cached)

/-- The finite public table can also start with previously read replies. Private
coins and the original signing log can stay inside the raw program. -/
theorem signedRaw_public_execution_from {A : Type} {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (P : OracleComp Raw A) (initial : Cache) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ (BbsWorldDraw limbs reps keys)) >>= fun z => simulateQ
        (Signing.Table.fixed (fun k => (initial k).getD (bbsPublicFunction z k))) P)
        =ᵈ Prod.fst <$> runPublic P initial := by
  classical
  obtain ⟨addresses,reach⟩ := Signing.Table.finiteKeys P
  let reader := collectBytes addresses initial
  refine ⟨possibleQueryKeys reader, fun keys covers => ?_⟩
  have law := bbsPublicExecution_from (limbs := limbs) (reps := reps) fits reader keys
    ((allQueriesSatisfy_possibleQueryKeys reader).mono (fun k hk => covers hk)) initial
  rw [collect_presample] at law
  simp only [Functor.map_map] at law
  let resume := fun cache : Cache => simulateQ (Signing.Table.fixed (fun k => (cache k).getD 0)) P
  have step := law.bind_left resume
  simp only [bind_map_left] at step
  refine EvalDistEq.trans (_root_.EvalDistEq.bind_right _ fun z => ?_) (step.trans ?_)
  · let answers := fun k => (initial k).getD (bbsPublicFunction z k)
    have agrees : ∀ k d, initial k = some d → d = answers k := by
      intro k d cell
      simp [answers, cell]
    have eq := fixed_agree P addresses reach answers
      (fun k => (run reader answers k).getD 0) (by
        intro k hk
        have read := collect_bytes_agree addresses initial answers agrees k (Or.inl hk)
        simp only [reader,read,Option.getD_some])
    rw [eq]
  · exact Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) P addresses 0 initial reach

/-- One lazy public SHA table exactly implements the sampled world for an arbitrary raw client
with private coins. The finite footprint is an existence device and does not change query cost. -/
theorem signedRaw_public_execution {A : Type} {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (P : OracleComp Raw A) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ (BbsWorldDraw limbs reps keys)) >>= fun z => simulateQ (Signing.Table.fixed (bbsPublicFunction z)) P)
        =ᵈ Prod.fst <$> runPublic P (fun _ => none) :=
  signedRaw_public_execution_from fits P (fun _ => none)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
