-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from IndependentProduct, PublicHiding and AbstractCommitment.
import Spec.Presentation.Algorithms
import VCVio.OracleComp.EvalDist.Sum
import VCVio.EvalDist.MeasureTVDist.Bind
import VCVio.EvalDist.MeasureTVDist.Event

/-! Independent finite products on the specification sampler. -/
namespace Proofs.Products
open Spec OracleComp OracleSpec ENNReal MeasureTheory
noncomputable section

variable {n : ℕ} {Y : Fin n → Type}

theorem nil {Z : Fin 0 → Type} (p : ∀ i, ProbComp (Z i)) :
    samples p = pure fun i => Fin.elim0 i := rfl

theorem cons {Z : Fin (n+1) → Type} (p : ∀ i, ProbComp (Z i)) :
    samples p = (do
      let x ← p 0
      Fin.cons (α := Z) x <$> samples (Y := fun i : Fin n => Z i.succ)
        (fun i => p i.succ)) := rfl

theorem congr_dist {A : Type} {p q p' q' : ProbComp A} (h : p =ᵈ p') (k : q =ᵈ q') :
    distance p q = distance p' q' := by
  let : MeasurableSpace A := ⊤
  change measureETVDist p q = measureETVDist p' q'
  unfold measureETVDist
  rw [h.evalDist_eq,k.evalDist_eq]

theorem distance_self {A : Type} (p : ProbComp A) : distance p p = 0 := by
  let : MeasurableSpace A := ⊤
  exact measureETVDist_self p

theorem distance_map {A B : Type} (h : A → B) (p q : ProbComp A) :
    distance (h <$> p) (h <$> q) ≤ distance p q := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  exact measureETVDist_map_le _ _ _ Measurable.of_discrete

theorem distance_bind {A B : Type} (p q : ProbComp A) (f g : A → ProbComp B)
    {a b : ℝ≥0∞} (first : distance p q ≤ a)
    (next : ∀ x, distance (f x) (g x) ≤ b) :
    distance (p >>= f) (q >>= g) ≤ a + b := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  apply (measureETVDist_triangle _ (q >>= f) _).trans
  refine add_le_add ((measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans first) ?_
  have h := measureETVDist_bind_bind_le_lintegral q f g Measurable.of_discrete Measurable.of_discrete
    (fun _ => b) (ae_evalDist_of_forall_mem_support q (fun x _ => next x))
  simpa using h

theorem product_distance (p q : (i : Fin n) → ProbComp (Y i)) (ε : Fin n → ℝ≥0∞)
    (each : ∀ i, distance (p i) (q i) ≤ ε i) :
    distance (samples p) (samples q) ≤ ∑ i, ε i := by
  induction n with
  | zero => rw [nil,nil,distance_self]; exact zero_le
  | succ n ih =>
    rw [cons,cons,Fin.sum_univ_succ]
    have tail := ih (Y := fun i => Y i.succ) (fun i => p i.succ) (fun i => q i.succ)
      (fun i => ε i.succ) (fun i => each i.succ)
    exact distance_bind _ _ _ _ (each 0) fun a =>
      (distance_map (Fin.cons (α := Y) a) _ _).trans tail

/-- Every realized component comes from its own local computation. -/
theorem product_support (p : (i : Fin n) → ProbComp (Y i))
    {v} (h : v ∈ support (samples p)) : ∀ i, v i ∈ support (p i) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [cons,mem_support_bind_iff] at h
    obtain ⟨a,ha,rest⟩ := h
    rw [support_map] at rest
    obtain ⟨w,hw,rfl⟩ := rest
    intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact ha
    | succ i =>
      rw [Fin.cons_succ]
      exact ih (Y := fun i => Y i.succ) (fun j => p j.succ) hw i

variable {F R U G : Type}

theorem product_map {n : ℕ} (f : Fin n → R → G) (a : Fin n → ProbComp R) :
    (fun r : Fin n → R => fun i => f i (r i)) <$> samples a =
      samples (fun i => f i <$> a i) := by
  induction n with
  | zero =>
    simp only [nil,map_pure]
    exact congrArg pure (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [cons,cons,bind_map_left,map_bind]
    refine congrArg (fun k => a 0 >>= k) ?_
    funext x
    rw [← ih (fun i => f i.succ) (fun i => a i.succ)]
    simp only [Functor.map_map]
    congr 1
    funext t i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]
    | succ i => simp only [Fin.cons_succ]

def exposed (setup : ProbComp U) (read : U → ProbComp G) : ProbComp (U × G) :=
  setup >>= fun u => Prod.mk u <$> read u

theorem exposed_at (setup : ProbComp U) (read : U → ProbComp G) (u : U) (p : G → Prop) :
    Pr{let z ← exposed setup read}[z.1 = u ∧ p z.2] =
      Pr{let a ← setup}[a = u] * Pr{let x ← read u}[p x] := by
  rw [exposed,prEvent_bind_eq_tsum,tsum_eq_single u]
  · rw [prEvent_map]
    simp
  · intro a ha
    rw [prEvent_map]
    simp [ha]

theorem supported_law (setup : ProbComp U) (f g : U → ProbComp G)
    (h : exposed setup f =ᵈ exposed setup g) (u : U) (hu : u ∈ support setup) :
    f u =ᵈ g u := by
  intro p
  have law := h.prEvent_eq (fun z => z.1 = u ∧ p z.2)
  rw [exposed_at, exposed_at] at law
  have pos : 0 < Pr{let a ← setup}[a = u] := (prEvent_pos_iff _ _).mpr ⟨u,hu,rfl⟩
  exact (ENNReal.mul_right_inj pos.ne' (prEvent_ne_top _)).mp law

end
end Proofs.Products
