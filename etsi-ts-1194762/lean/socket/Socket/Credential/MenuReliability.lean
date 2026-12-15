-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SetupMenu

/-! # Reliability after observing public parameters

The verifier can choose a request based on the public setup and on
earlier proofs. Every possible path is covered by one list of allowed
request slots. A separate exact theorem needs no such finite list when
each request succeeds with probability one on its own. -/

namespace Socket.Credential.Session.Visible

open OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {A B I S : Type}

def Rejected (bad : A → I → B → Prop) (a : A) (v : History S Unit I B) : Prop :=
  ∃ e ∈ v.1, bad a e.1.1 e.2.1

theorem uniform_event {C D : Type} (p : ProbComp C) (k : C → ProbComp D) (event : D → Prop)
    (b : ℝ≥0∞) (bound : ∀ a ∈ support p, Pr{let z ← k a}[event z] ≤ b) :
    Pr{let z ← p >>= k}[event z] ≤ b := by
  let : MeasurableSpace C := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete]
  exact average_le p _ bound

theorem union_event {C D : Type} (p : ProbComp C) (k : C → ProbComp D)
    (bad : C → Prop) (event : D → Prop) (b : ℝ≥0∞)
    (bound : ∀ a ∈ support p, ¬bad a → Pr{let z ← k a}[event z] ≤ b) :
    Pr{let z ← p >>= k}[event z] ≤ Pr{let a ← p}[bad a] + b := by
  classical
  let : MeasurableSpace C := ⊤
  let cost := fun a => Pr{let z ← (pure a : ProbComp C)}[bad z]
  have E : ∫⁻ a, cost a ∂𝒟[p] = Pr{let a ← p}[bad a] := by
    have H := prEvent_bind_eq_lintegral_of_discrete p pure bad
    rw [bind_pure] at H
    exact H.symm
  have K : ∫⁻ a, cost a + b ∂𝒟[p] = Pr{let a ← p}[bad a] + b := by
    rw [lintegral_add_right _ Measurable.of_discrete,E]
    simp
  rw [← K,prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_mono_ae (ae_evalDist_of_forall_mem_support p fun a ha => ?_)
  by_cases h : bad a
  · have full : cost a = 1 := by simp [cost,h]
    exact (prEvent_le_one _).trans (le_add_right full.ge)
  exact (bound a ha h).trans (le_add_left le_rfl)

variable (f : A → I → ProbComp B) (bad : A → I → B → Prop)

noncomputable def fail (a : A) (i : I) := Pr{let y ← f a i}[bad a i y]

theorem conditional_failure (a : A) (play : List (Round S I B)) (s : S) (slots : List I)
    (ok : Allowed f a play s slots) :
    Pr{let z ← run (answer f a) play s ()}[Rejected bad a z] ≤ cost slots (fail f bad a) := by
  induction play generalizing s slots with
  | nil => simp [run,Rejected]
  | cons t ts ih =>
    rw [run]
    refine uniform_event _ _ _ _ (fun q hq => ?_)
    obtain ⟨left,hperm,more⟩ := ok q hq
    have sum : cost slots (fail f bad a) =
        fail f bad a q.1 + cost left (fail f bad a) := by
      simpa only [cost,List.map_cons,List.sum_cons] using (hperm.map (fail f bad a)).sum_eq
    have first : fail f bad a q.1 =
        Pr{let out ← answer f a q.1 q.2.2}[bad a q.1 out.1] := by
      rw [answer,prEvent_map]
      rfl
    rw [sum,first]
    refine union_event _ _ _ _ _ (fun out ho good => ?_)
    rw [← map_eq_pure_bind,prEvent_map]
    refine (prEvent_mono _ _ _ ?_).trans (ih _ left (more out ho))
    rintro tail ⟨e,he,b⟩
    rcases List.mem_cons.mp he with h | h
    · subst e
      exact False.elim (good b)
    · exact ⟨e,h,b⟩

theorem reliability (p : ProbComp A) (play : A → List (Round S I B)) (start : A → S)
    (slots : List I)
    (ok : ∀ a ∈ support p, Allowed f a (play a) (start a) slots)
    (loss : I → ℝ≥0∞)
    (one : ∀ i ∈ slots, Pr{let z ← showWith p (fun a => f a i)}[bad z.1 i z.2] ≤ loss i) :
    Pr{let z ← interact p f play start}[Rejected bad z.1 z.2] ≤ cost slots loss := by
  let : MeasurableSpace A := ⊤
  rw [interact,showWith,prEvent_bind_eq_lintegral_of_discrete]
  refine le_trans (b := average p (fun a => cost slots (fail f bad a))) ?_ ?_
  · refine lintegral_mono_ae (ae_evalDist_of_forall_mem_support p (fun a ha => ?_))
    rw [prEvent_map]
    exact conditional_failure f bad _ _ _ _ (ok a ha)
  rw [average_cost]
  refine cost_mono slots (fun i hi => ?_)
  have K := one i hi
  simp only [showWith,prEvent_bind_eq_lintegral_of_discrete,prEvent_map] at K
  exact K


theorem supported_response (p : ProbComp A)
    (one : ∀ i, Pr{let z ← showWith p (fun a => f a i)}[¬bad z.1 i z.2] = 1)
    (a : A) (ha : a ∈ support p) (i : I) (y : B) (hy : y ∈ support (f a i)) :
    ¬bad a i y := by
  apply (prEvent_eq_one_iff _ _).mp (one i) (a,y)
  exact (mem_support_bind_iff _ _ _).mpr ⟨a,ha,by rw [support_map]; exact ⟨y,hy,rfl⟩⟩

/-- No limit on the public menu or a priori cap on the number of
uses of any particular option. The actual play still has finite length. -/
theorem perfect_history (p : ProbComp A) (play : A → List (Round S I B)) (start : A → S)
    (one : ∀ i, Pr{let z ← showWith p (fun a => f a i)}[¬bad z.1 i z.2] = 1) :
    Pr{let z ← interact p f play start}[¬Rejected bad z.1 z.2] = 1 := by
  apply (prEvent_eq_one_iff _ _).mpr
  intro z hz
  simp only [interact,showWith,mem_support_bind_iff,support_map] at hz
  obtain ⟨a,ha,tail,ht,rfl⟩ := hz
  suffices H : ∀ ts s (v : History S Unit I B), v ∈ support (run (answer f a) ts s ()) →
      ¬Rejected bad a v from H _ _ _ ht
  intro ts
  induction ts with
  | nil =>
    intro s v hv
    simp [run] at hv
    subst v
    simp [Rejected]
  | cons t ts ih =>
    intro s v hv
    simp only [run,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hv
    obtain ⟨q,_,out,ho,rest,hr,rfl⟩ := hv
    rw [answer,support_map] at ho
    obtain ⟨y,hy,rfl⟩ := ho
    rintro ⟨e,he,b⟩
    rcases List.mem_cons.mp he with h | h
    · subst e
      exact supported_response f bad p one a ha _ _ hy b
    · exact ih _ _ hr ⟨e,h,b⟩

end Socket.Credential.Session.Visible
