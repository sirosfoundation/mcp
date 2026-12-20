-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.LocalCacheCover
import Socket.Credential.OraclePartition

/-! # Exact transport through one tag of a shared table

The provider only needs a local law. The complement includes all other
tags, with all earlier replies visible. An interaction on this tag has
the same distinguishing distance before and after restoring those
other replies. The contact charge is computed entirely on this tag. -/

namespace Socket.Credential.LocalCache
open OracleComp OracleSpec ENNReal MeasureTheory
open OracleObservation (Program Extends)
open OracleImage (Partition project)

variable {A D E H R : Type} (p : Partition D E H) (σ : Cache H R)

def restore (z : A × Cache D R) : A × Cache H R :=
  (z.1,p.merge z.2 (project p.right σ))

def install (z : A × Cache D R) : A × Cache H R :=
  restore p σ (attach (project p.left σ) z)

theorem restore_left (z : A × Cache D R) :
    project p.left (restore p σ z).2 = z.2 :=
  (p.sections _ _).1

theorem install_parts (z : A × Cache D R) :
    project p.left (install p σ z).2 = overlay (project p.left σ) z.2 ∧
    project p.right (install p σ z).2 = project p.right σ :=
  p.sections _ _

theorem install_extends (z : A × Cache D R) : Extends (install p σ z).2 σ := by
  intro h v old
  have E := p.cover h
  cases eq : p.read h with
  | inl d =>
    have e : p.left d = h := by rw [eq] at E; exact E
    subst h
    exact (congrFun (install_parts p σ z).1 d).trans (preserves (project p.left σ) z.2 d v old)
  | inr j =>
    have e : p.right j = h := by rw [eq] at E; exact E
    subst h
    exact (congrFun (install_parts p σ z).2 j).trans old

theorem restore_tv (M N : ProbComp (A × Cache D R)) :
    Session.tv (restore p σ <$> M) (restore p σ <$> N) = Session.tv M N := by
  let : MeasurableSpace (A × Cache D R) := ⊤
  let : MeasurableSpace (A × Cache H R) := ⊤
  let f := fun z : A × Cache H R => (z.1,project p.left z.2)
  have e : (fun a => f (restore p σ a)) = id (α := A × Cache D R) :=
    funext fun z => Prod.ext rfl (restore_left p σ z)
  refine le_antisymm (measureETVDist_map_le _ _ _ Measurable.of_discrete) ?_
  have rev := measureETVDist_map_le (restore p σ <$> M) (restore p σ <$> N) f Measurable.of_discrete
  rw [Functor.map_map,Functor.map_map,e,id_map,id_map] at rev
  exact rev

theorem touch_project (τ : Cache D R) :
    Touch σ (p.merge τ (fun _ => none)) ↔ Touch (project p.left σ) τ := by
  constructor
  · rintro ⟨h,old,hit⟩
    have e := p.cover h
    cases t : p.read h with
    | inl d =>
      have eq : p.left d = h := by rw [t] at e; exact e
      exact ⟨d,by simpa only [project,Function.comp_apply,eq] using old,
        by simpa only [Partition.merge,t,Sum.elim_inl] using hit⟩
    | inr j => simp [Partition.merge,t] at hit
  · rintro ⟨d,old,hit⟩
    exact ⟨p.left d,old,by simpa only [Partition.merge,p.l,Sum.elim_inl] using hit⟩

variable [DecidableEq H] [DecidableEq D] [SampleableType R]
    (P : Program D R A)

theorem run_tag :
    (simulateQ roImpl (simulateQ (OracleImage.translate p.left) P)).run σ =
      restore p σ <$> (simulateQ roImpl P).run (project p.left σ) := by
  have inj : Function.Injective p.left := by
    intro x y e
    simpa [p.l] using congrArg p.read e
  have sep : ∀ a b, p.left a ≠ p.right b := by
    intro a b e
    simpa [p.l,p.r] using congrArg p.read e
  have law := OracleImage.run_bind p.left p.right inj sep σ P
    (fun x c d => pure (x,p.merge c d))
  simp only [p.identity,Prod.mk.eta,bind_pure] at law
  rw [map_eq_bind_pure_comp]
  exact law

theorem tag_charge :
    charge (simulateQ (OracleImage.translate p.left) P) σ = charge P (project p.left σ) := by
  unfold charge fresh
  rw [run_tag,prEvent_map]
  apply prEvent_congr
  intro z
  exact touch_project p σ z.2

theorem tag_distance (S : ProbComp (A × Cache D R)) :
    Session.tv ((simulateQ roImpl (simulateQ (OracleImage.translate p.left) P)).run σ) (install p σ <$> S) =
      Session.tv ((simulateQ roImpl P).run (project p.left σ))
        (attach (project p.left σ) <$> S) := by
  rw [run_tag,← restore_tv p σ _ (attach (project p.left σ) <$> S),Functor.map_map]
  rfl

theorem tagged (S : ProbComp (A × Cache D R)) {δ : ℝ≥0∞}
    (h : Session.tv (fresh P) S ≤ δ) :
    Session.tv ((simulateQ roImpl (simulateQ (OracleImage.translate p.left) P)).run σ) (install p σ <$> S) ≤
      δ + charge P (project p.left σ) := by
  rw [tag_distance]
  exact simulate P _ S h

theorem tagged_cover (S : ProbComp (A × Cache D R)) {δ β : ℝ≥0∞}
    (h : Session.tv (fresh P) S ≤ δ) (c : Finset D)
    (cover : Covers P (project p.left σ) c)
    (per : ∀ x ∈ c, visit P x ≤ β) :
    Session.tv ((simulateQ roImpl (simulateQ (OracleImage.translate p.left) P)).run σ) (install p σ <$> S) ≤
      δ + c.card * β :=
  (tagged p σ P S h).trans (add_le_add le_rfl (charge_le_card P _ c cover per))

end Socket.Credential.LocalCache
