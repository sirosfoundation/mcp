-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IndependentCompleteness

/-! # Independent public parameters can be sampled first

Reorder the local computations into one public setup followed by the
proof phase. Every local parameter remains in the view. A setup can
include independently sampled subparameters of arbitrary types.
The common public data, including the commitment parameters, are fixed
before these independent draws. This one-call law does not allow an
adaptive statement to depend on the freshly generated subparameters. -/

namespace Socket.Credential.Independent
open OracleComp OracleSpec ENNReal MeasureTheory

variable {n : ℕ} {S Y : Fin n → Type}

abbrev Pack (S Y : Fin n → Type) (i : Fin n) := S i × Y i

def zip (s : ∀ i, S i) (y : ∀ i, Y i) : ∀ i, Pack S Y i := fun i => (s i,y i)

def together (params : ∀ i, ProbComp (S i)) (run : ∀ i, S i → ProbComp (Y i)) :=
  packages (Y := Pack S Y) (fun i => do
    let a ← params i
    Prod.mk a <$> run i a)

def separate (params : ∀ i, ProbComp (S i)) (run : ∀ i, S i → ProbComp (Y i)) :
    ProbComp (∀ i, Pack S Y i) := do
  let s ← packages params
  zip s <$> packages (fun i => run i (s i))

private theorem zip_cons {S Y : Fin (n+1) → Type}
    (a : S 0) (s : ∀ i : Fin n, S i.succ)
    (b : Y 0) (y : ∀ i : Fin n, Y i.succ) :
    zip (Fin.cons (α := S) a s) (Fin.cons (α := Y) b y) =
      Fin.cons (α := Pack S Y) (a,b)
        (zip (S := fun i => S i.succ) (Y := fun i => Y i.succ) s y) := by
  funext i
  cases i using Fin.cases with
  | zero => simp only [zip,Fin.cons_zero]
  | succ i => simp only [zip,Fin.cons_succ]

theorem params_first (params : ∀ i, ProbComp (S i)) (run : ∀ i, S i → ProbComp (Y i)) :
    together params run =ᵈ separate params run := by
  induction n with
  | zero =>
    simp only [together,separate,packages,pure_bind,map_pure]
    have eq : (fun i : Fin 0 => Fin.elim0 (α := Pack S Y i) i) =
        zip (S := S) (Y := Y) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) :=
      funext fun i => Fin.elim0 i
    rw [eq]
  | succ n ih =>
    let s : Fin n → Type := fun i => S i.succ
    let y : Fin n → Type := fun i => Y i.succ
    let a : ∀ i, ProbComp (s i) := fun i => params i.succ
    let b : ∀ i, s i → ProbComp (y i) := fun i => run i.succ
    have tail := ih a b
    rw [together,packages,separate,packages]
    simp only [bind_assoc,bind_map_left]
    refine EvalDistEq.bind_right _ fun z => ?_
    have swap := EvalDistEq.bind_bind_swap (run 0 z) (packages a)
      (fun u t => Fin.cons (α := Pack S Y) (z,u) <$>
        (zip (Y := y) t <$> packages (fun i => b i (t i))))
    refine EvalDistEq.trans ?_ (swap.trans ?_)
    · refine EvalDistEq.bind_right _ fun u => ?_
      have eq := tail.map (Fin.cons (α := Pack S Y) (z,u))
      rw [separate,map_bind] at eq
      exact eq
    · refine EvalDistEq.bind_right _ fun t => ?_
      rw [packages]
      simp only [map_bind,Fin.cons_zero,Fin.cons_succ,Functor.map_map,zip_cons]
      rfl

variable {T V : Type} (params : ∀ i, ProbComp (S i))
  (prepare : ProbComp T) (visible : T → V)
  (p : T → ∀ i, S i → ProbComp (Y i))

def twoStage : ProbComp (V × (∀ i, Pack S Y i)) := do
  let s ← packages params
  let t ← prepare
  let y ← packages (fun i => p t i (s i))
  pure (visible t,zip s y)

/-- In both experiments the observer sees all of the setup. The only
reordering is of independent random choices. -/
theorem twoStage_law :
    twoStage params prepare visible p =ᵈ (do
      let t ← prepare
      Prod.mk (visible t) <$> together params (p t)) := by
  unfold twoStage
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun t => ?_)
  have h := (params_first params (p t)).symm.map (Prod.mk (visible t))
  rw [separate,map_bind] at h
  simp only [Functor.map_map] at h
  simp only [map_eq_bind_pure_comp] at h ⊢
  exact h

def packet {U W : Type} (init : ProbComp U) (prove : U → ProbComp W) :
    ProbComp (U × W) := do
  let a ← init
  Prod.mk a <$> prove a

/-- Each proof can have different real and simulated setup laws.
Require closeness on true local inputs, keeping the local parameters
in the measured view. The simulator receives only the public view.
The preparation coins need not be uniquely determined by that view. -/
theorem twoStage_privacy (simParams : ∀ i, ProbComp (S i))
    (dummy : ProbComp V) (sim : V → ∀ i, S i → ProbComp (Y i))
    (hideCost : ℝ≥0∞) (loss : Fin n → ℝ≥0∞)
    (hide : distance (visible <$> prepare) dummy ≤ hideCost)
    (localProofs : ∀ t ∈ support prepare, ∀ i,
      distance (packet (params i) (p t i)) (packet (simParams i) (sim (visible t) i)) ≤ loss i) :
    distance (twoStage params prepare visible p) (twoStage simParams dummy id sim) ≤
      (∑ i, loss i) + hideCost := by
  let : MeasurableSpace (V × (∀ i, Pack S Y i)) := ⊤
  let : MeasurableSpace V := ⊤
  let f := fun t => Prod.mk (visible t) <$> together params (p t)
  let g := fun v => Prod.mk v <$> together simParams (sim v)
  have law := measureETVDist_congr (twoStage_law params prepare visible p)
    (twoStage_law simParams dummy id sim)
  refine law.trans_le ?_
  change distance (prepare >>= f) (dummy >>= g) ≤ _
  refine (measureETVDist_triangle _ ((visible <$> prepare) >>= g) _).trans ?_
  refine add_le_add ?_ ((measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans hide)
  rw [bind_map_left]
  let : MeasurableSpace T := ⊤
  have h := measureETVDist_bind_bind_le_lintegral prepare f (fun t => g (visible t))
    Measurable.of_discrete Measurable.of_discrete (fun _ => ∑ i, loss i)
    (ae_evalDist_of_forall_mem_support prepare (fun t ht =>
      (distance_map (Prod.mk (visible t)) _ _).trans
        (packages_distance (Y := Pack S Y)
          (fun i => packet (params i) (p t i))
          (fun i => packet (simParams i) (sim (visible t) i)) loss (localProofs t ht))))
  simpa using h

def verifies (check : ∀ i, S i → V → Y i → Prop)
    (z : V × (∀ i, Pack S Y i)) := ∀ i, check i (z.2 i).1 z.1 (z.2 i).2

theorem twoStage_complete (check : ∀ i, S i → V → Y i → Prop)
    (loss : Fin n → ℝ≥0∞)
    (localProofs : ∀ t ∈ support prepare, ∀ i,
      Pr{let z ← packet (params i) (p t i)}[¬ check i z.1 (visible t) z.2] ≤ loss i) :
    Pr{let z ← twoStage params prepare visible p}[¬ verifies check z] ≤ ∑ i, loss i := by
  let : MeasurableSpace T := ⊤
  rw [(twoStage_law params prepare visible p).prEvent_eq,prEvent_bind_eq_lintegral_of_discrete]
  have const : (∫⁻ _ : T, ∑ i, loss i ∂𝒟[prepare]) = ∑ i, loss i := by simp
  refine le_trans ?_ const.le
  refine lintegral_mono_ae (ae_evalDist_of_forall_mem_support prepare ?_)
  intro t ht
  rw [prEvent_map]
  refine (prEvent_mono _ _ _ ?_).trans
    (packages_failure (Y := Pack S Y) (fun i => packet (params i) (p t i))
      (fun i z => ¬ check i z.1 (visible t) z.2) loss (localProofs t ht))
  intro out bad
  by_contra! good
  exact bad good

theorem twoStage_perfect (check : ∀ i, S i → V → Y i → Prop)
    (localProofs : ∀ t ∈ support prepare, ∀ i,
      Pr{let z ← packet (params i) (p t i)}[check i z.1 (visible t) z.2] = 1) :
    Pr{let z ← twoStage params prepare visible p}[verifies check z] = 1 := by
  rw [(twoStage_law params prepare visible p).prEvent_eq]
  apply (prEvent_eq_one_iff _ _).mpr
  intro z hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨t,ht,tail⟩ := hz
  rw [support_map] at tail
  obtain ⟨ys,hys,rfl⟩ := tail
  exact fun i => (prEvent_eq_one_iff _ _).mp (localProofs t ht i) _ (packages_support _ hys i)

end Socket.Credential.Independent
