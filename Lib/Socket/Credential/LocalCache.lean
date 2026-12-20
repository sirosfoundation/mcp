-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AdaptiveSession
import Socket.Proofs.Priv.OracleReadback

/-! # A local simulation rule for arbitrary adaptive lazy-oracle programs

The observable is the full return value together with the final table.
A rejection can occur after any number of reads. The table survives it.
The fresh experiment starts with no entries. A single event records any
contact between that experiment's final domain and the initial domain. -/

namespace Socket.Credential.LocalCache
open OracleComp OracleSpec ENNReal MeasureTheory
open OracleObservation (Program Extends supported_fixed)

variable {A B H R : Type}

/-- Retain all previous replies. Only a previously empty address gets a new value. -/
def overlay (σ τ : Cache H R) : Cache H R := fun x => (σ x).or (τ x)

def attach (σ : Cache H R) (z : A × Cache H R) : A × Cache H R :=
  (z.1,overlay σ z.2)

def Touch (σ τ : Cache H R) : Prop := ∃ x, (σ x).isSome ∧ (τ x).isSome

theorem preserves (σ τ : Cache H R) : Extends (overlay σ τ) σ := by
  intro x r hr
  simp [overlay,hr]

theorem untouched (σ τ : Cache H R) (miss : ¬ Touch σ τ) : Extends (overlay σ τ) τ := by
  intro x r hr
  cases h : σ x with
  | none => simp [overlay,h,hr]
  | some _ => exact (miss ⟨x,by simp [h],by simp [hr]⟩).elim

theorem attached (σ : Cache H R) (S : ProbComp (A × Cache H R))
    {z} (hz : z ∈ support (attach σ <$> S)) : Extends z.2 σ := by
  rw [support_map] at hz
  obtain ⟨t,_,rfl⟩ := hz
  exact preserves σ t.2

private theorem branch (p : ProbComp B) (f g : B → ProbComp A) (bad : A → Prop)
    (a : A → A) (h : ∀ b, Session.tv (f b) (a <$> g b) ≤ Pr{let z ← g b}[bad z]) :
    Session.tv (p >>= f) (a <$> (p >>= g)) ≤ Pr{let z ← p >>= g}[bad z] := by
  let : MeasurableSpace B := ⊤
  rw [map_bind,prEvent_bind_eq_lintegral_of_discrete]
  refine (Session.weighted p p f _ (fun b => Pr{let z ← g b}[bad z]) (fun b _ => h b)).trans ?_
  rw [Session.same,zero_add]
  exact le_rfl

variable [DecidableEq H] [SampleableType R]

noncomputable def fresh (P : Program H R A) : ProbComp (A × Cache H R) :=
  (simulateQ roImpl P).run (fun _ => none)

noncomputable def charge (P : Program H R A) (σ : Cache H R) : ℝ≥0∞ :=
  Pr{let z ← fresh P}[Touch σ z.2]

theorem real_extends (P : Program H R A) (σ : Cache H R)
    {z} (hz : z ∈ support ((simulateQ roImpl P).run σ)) : Extends z.2 σ :=
  (supported_fixed P σ z.2 z.1 hz).1

omit [SampleableType R] in
private theorem overlay_write (σ τ : Cache H R) (x : H) (r : R) (off : σ x = none) :
    Function.update (overlay σ τ) x (some r) = overlay σ (Function.update τ x (some r)) := by
  funext y
  by_cases e : y = x
  · subst y
    simp [overlay,off]
  · simp [overlay,e]

/-- At the first read in the old domain the fresh path must contain
that cell even if the remaining program stops immediately. -/
private theorem certain (σ τ : Cache H R) (x : H) (old : (σ x).isSome)
    (k : R → Program H R A) :
    Pr{let z ← (roStep x).run τ >>= fun w => (simulateQ roImpl (k w.1)).run w.2}[Touch σ z.2] = 1 := by
  apply prEvent_eq_one_of_forall_mem_support
  intro z hz
  cases hx : τ x with
  | some r =>
    rw [Derived.roStep_run_cached x τ hx,pure_bind] at hz
    exact ⟨x,old,Option.isSome_iff_exists.mpr ⟨r,real_extends (k r) τ hz x r hx⟩⟩
  | none =>
    rw [roStep_run_fresh x τ hx,bind_map_left,mem_support_bind_iff] at hz
    obtain ⟨r,_,hz⟩ := hz
    exact ⟨x,old,Option.isSome_iff_exists.mpr
      ⟨r,real_extends (k r) (Function.update τ x (some r)) hz x r (Function.update_self ..)⟩⟩

private theorem compare (P : Program H R A) (σ τ : Cache H R) :
    Session.tv ((simulateQ roImpl P).run (overlay σ τ))
      (attach σ <$> (simulateQ roImpl P).run τ) ≤
    Pr{let z ← (simulateQ roImpl P).run τ}[Touch σ z.2] := by
  induction P using OracleComp.inductionOn generalizing τ with
  | pure a =>
    simp only [simulateQ_pure,StateT.run_pure,map_pure,attach,Session.same]
    exact zero_le
  | query_bind i k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    cases i with
    | inl n =>
      simp only [roImpl,StateT.run_lift,bind_assoc,pure_bind]
      exact branch _ _ _ _ _ (fun r => ih r τ)
    | inr x =>
      simp only [roImpl]
      cases hs : σ x with
      | some r =>
        erw [certain σ τ x (by simp [hs]) k]
        let : MeasurableSpace (A × Cache H R) := ⊤
        exact measureETVDist_le_one _ _
      | none =>
        have same : overlay σ τ x = τ x := by simp [overlay,hs]
        cases hx : τ x with
        | some r =>
          rw [Derived.roStep_run_cached x _ (same.trans hx),pure_bind,
            Derived.roStep_run_cached x τ hx,pure_bind]
          exact ih r τ
        | none =>
          simp only [roStep_run_fresh x _ (same.trans hx),roStep_run_fresh x τ hx,bind_map_left,
            overlay_write σ τ x _ hs]
          exact branch _ _ _ _ _ (fun r => ih r (Function.update τ x (some r)))

theorem contact (P : Program H R A) (σ : Cache H R) :
    Session.tv ((simulateQ roImpl P).run σ) (attach σ <$> fresh P) ≤ charge P σ := by
  have eq : overlay σ (fun _ => none) = σ := by
    funext x
    cases h : σ x <;> simp [overlay,h]
  simpa only [eq,charge,fresh] using compare P σ (fun _ => none)

/-- The only privacy premise concerns the fresh output and *whole*
fresh cache. No trace of the real run on the prior is given to S. -/
theorem simulate (P : Program H R A) (σ : Cache H R) (S : ProbComp (A × Cache H R))
    {δ : ℝ≥0∞} (h : Session.tv (fresh P) S ≤ δ) :
    Session.tv ((simulateQ roImpl P).run σ) (attach σ <$> S) ≤ δ + charge P σ := by
  let : MeasurableSpace (A × Cache H R) := ⊤
  rw [add_comm]
  exact (measureETVDist_triangle _ (attach σ <$> fresh P) _).trans
    (add_le_add (contact P σ) ((measureETVDist_map_le _ _ _ Measurable.of_discrete).trans h))

end Socket.Credential.LocalCache
