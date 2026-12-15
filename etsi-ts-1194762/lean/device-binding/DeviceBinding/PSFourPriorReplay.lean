-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.OracleReadback
import Socket.Credential.Erasure
import Socket.Proofs.S3.Cache

/-! # Reusing a logical oracle, with every attempted access still observable

A complete fresh run is a witness for an execution after any consistent
prior reads. Compatible traces have at least their original mass, including
traces which actually reread a prior reply. No conditioning on success.
-/

namespace DeviceBinding.PriorReplay

open Socket Socket.OracleObservation Socket.Credential.Session
open OracleComp OracleSpec ENNReal MeasureTheory

variable {K V Y : Type} [DecidableEq K] [SampleableType V]
variable (old : Cache K V)

/-- Earlier answers are retained on disagreements. -/
def joinTable (prior new : Cache K V) : Cache K V :=
  fun i => (prior i).or (new i)

def Clashes (prior new : Cache K V) : Prop :=
  ∃ k a b, prior k = some a ∧ new k = some b ∧ a ≠ b

def Touches (prior new : Cache K V) : Prop :=
  ∃ k, (prior k).isSome ∧ (new k).isSome

def merge (z : Y × Cache K V) : Y × Cache K V := (z.1,joinTable old z.2)

omit [SampleableType V] in
private theorem update_merge (key : K) (c : Cache K V) (v : V)
    (h : old key = none) :
    Function.update (joinTable old c) key (some v) =
    joinTable old (Function.update c key (some v)) := by
  funext k
  by_cases e : k = key
  · subst k
    simp [joinTable,h]
  · simp [joinTable,e]

private theorem clash_zero (p : Program K V Y) (c : Cache K V)
    (event : Y × Cache K V → Prop) (h : Clashes old c) :
    Pr{let z ← (simulateQ roImpl p).run c}[event (merge old z) ∧ ¬Clashes old z.2] = 0 := by
  obtain ⟨k,a,b,h₁,h₂,ne⟩ := h
  refine prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz bad => ?_)
  exact bad.2 ⟨k,a,b,h₁,(supported_fixed p c z.2 z.1 hz).1 k b h₂,ne⟩

/-- All consistent outcomes, including successful cache hits, survive.
No resampling premise is needed at an occupied address. -/
theorem mass (p : Program K V Y) (c : Cache K V) (event : Y × Cache K V → Prop) :
    Pr{let z ← (simulateQ roImpl p).run c}[event (merge old z) ∧ ¬Clashes old z.2] ≤
    Pr{let z ← (simulateQ roImpl p).run (joinTable old c)}[event z] := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure v =>
    simp only [simulateQ_pure,StateT.run_pure]
    by_cases h : event (v,joinTable old c)
    · simp [h,merge]
    · simp [h,merge]
  | query_bind t next ih =>
    cases t with
    | inl n =>
      simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,roImpl,StateT.run_lift,bind_assoc,pure_bind]
      exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun v => ih v c
    | inr k =>
      simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,roImpl]
      cases he : old k with
      | none =>
        have sameAt : joinTable old c k = c k := by simp [joinTable,he]
        cases hc : c k with
        | some a =>
          rw [Derived.roStep_run_cached k c hc,Derived.roStep_run_cached k _ (sameAt.trans hc),pure_bind,pure_bind]
          exact ih a c
        | none =>
          rw [roStep_run_fresh _ _ hc,roStep_run_fresh _ _ (sameAt.trans hc),bind_map_left,bind_map_left]
          refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun v => ?_
          rw [update_merge old k c v he]
          exact ih v _
      | some a =>
        have atOld : joinTable old c k = some a := by simp [joinTable,he]
        rw [Derived.roStep_run_cached k _ atOld,pure_bind]
        cases hc : c k with
        | some b =>
          rw [Derived.roStep_run_cached k c hc,pure_bind]
          by_cases eq : a = b
          · subst b
            exact ih a c
          · exact (clash_zero old (next b) c event ⟨k,a,b,he,hc,eq⟩).trans_le zero_le
        | none =>
          rw [roStep_run_fresh _ _ hc,bind_map_left]
          refine prEvent_bind_le_of_forall_le _ _ _ fun b => ?_
          by_cases eq : a = b
          · subst b
            have m : joinTable old (Function.update c k (some a)) = joinTable old c := by
              funext i
              by_cases e : i = k
              · subst i
                simp [joinTable,he]
              · simp [joinTable,e]
            rw [← m]
            exact ih a _
          · exact (clash_zero old (next b) _ event
              ⟨k,a,b,he,Function.update_self ..,eq⟩).trans_le zero_le

omit [DecidableEq K] [SampleableType V] in
theorem merge_empty : joinTable old (fun _ => none) = old := by
  funext k
  unfold joinTable
  cases old k <;> rfl

theorem replay (p : Program K V Y) (z : Y × Cache K V)
    (hz : z ∈ support ((simulateQ roImpl p).run (fun _ => none)))
    (consistent : ¬Clashes old z.2) :
    merge old z ∈ support ((simulateQ roImpl p).run old) := by
  have B := mass old p (fun _ => none) (· = merge old z)
  rw [merge_empty] at B
  obtain ⟨_,h,rfl⟩ := (prEvent_pos_iff _ _).mp
    (lt_of_lt_of_le ((prEvent_pos_iff _ _).mpr ⟨z,hz,rfl,consistent⟩) B)
  exact h

variable (p : Program K V Y) (project : Y × Cache K V → Y × Cache K V)
    (agrees : ∀ z, ¬ Clashes old z.2 → project z = merge old z)

include agrees in
private theorem mass_le (B : Y × Cache K V → Prop) :
    Pr{let z ← project <$> (simulateQ roImpl p).run (fun _ => none)}[B z] ≤
      Pr{let z ← (simulateQ roImpl p).run old}[B z] +
      Pr{let z ← (simulateQ roImpl p).run (fun _ => none)}[Clashes old z.2] := by
  rw [prEvent_map,prEvent_eq_prEvent_and_add_prEvent_and_not _ _ (fun z => Clashes old z.2),add_comm]
  refine add_le_add ?_ (prEvent_mono _ _ _ (fun _ h => h.2))
  have L := mass old p (fun _ => none) B
  rw [merge_empty] at L
  refine (prEvent_mono _ _ _ ?_).trans L
  intro z h
  exact ⟨(agrees z h.2) ▸ h.1,h.2⟩

include agrees in
/-- Only disagreement, not every previous read, has to be paid for.
A total projection may replace conflicts with a public abort. -/
theorem distance :
    tv ((simulateQ roImpl p).run old)
      (project <$> (simulateQ roImpl p).run (fun _ => none)) ≤
      Pr{let z ← (simulateQ roImpl p).run (fun _ => none)}[Clashes old z.2] := by
  let : MeasurableSpace (Y × Cache K V) := ⊤
  refine iSup_le fun B => ?_
  apply ENNReal.absDiff_le_iff.mpr
  have L := mass_le old p project agrees (· ∈ B.1)
  have R := byComplement _ _ (· ∈ B.1) _ (mass_le old p project agrees _)
  rw [prEvent_eq_evalDist_of_discrete,prEvent_eq_evalDist_of_discrete] at L R
  exact ⟨R,L⟩

/-- A public transformation of any fresh simulator. The cache keeps
the old replies and all new cells. A disagreeing packet is suppressed. -/
noncomputable def protect (z : Option Y × Cache K V) : Option Y × Cache K V := by
  classical
  exact (if Clashes old z.2 then none else z.1,joinTable old z.2)

omit [DecidableEq K] [SampleableType V] in
theorem protect_extends (z : Option Y × Cache K V) :
    Extends (protect old z).2 old ∧ Extends (protect old z).2 z.2 ∨
    Extends (protect old z).2 old ∧ (protect old z).1 = none := by
  have kept : Extends (protect old z).2 old := by
    intro k v h
    simp [protect,joinTable,h]
  by_cases h : Clashes old z.2
  · exact Or.inr ⟨kept,by simp [protect,h]⟩
  refine Or.inl ⟨kept, fun k v hv => ?_⟩
  cases he : old k with
  | none => simp [protect,joinTable,he,hv]
  | some a =>
    have e : a = v := Classical.byContradiction fun hn => h ⟨k,a,v,he,hv,hn⟩
    exact e ▸ kept k a he

theorem charge (client : Program K V (Option Y)) (sim : ProbComp (Option Y × Cache K V))
    {δ : ℝ≥0∞}
    (law : tv ((simulateQ roImpl client).run (fun _ => none)) sim ≤ δ) :
    tv ((simulateQ roImpl client).run old) (protect old <$> sim) ≤
      Pr{let z ← (simulateQ roImpl client).run (fun _ => none)}[Touches old z.2] + δ := by
  let : MeasurableSpace (Option Y × Cache K V) := ⊤
  let fresh := (simulateQ roImpl client).run (fun _ => none)
  refine (measureETVDist_triangle _ (protect old <$> fresh) _).trans (add_le_add ?_
    ((measureETVDist_map_le fresh sim (protect old) Measurable.of_discrete).trans law))
  refine (distance old client (protect old) (fun z h => by simp [protect,h,merge])).trans ?_
  refine prEvent_mono _ _ _ ?_
  rintro z ⟨k,a,b,ha,hb,_⟩
  exact ⟨k,by rw [ha]; rfl,by rw [hb]; rfl⟩

end DeviceBinding.PriorReplay
