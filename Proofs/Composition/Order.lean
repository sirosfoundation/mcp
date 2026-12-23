-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from PublicParameters for the independent specification sampler.
import Proofs.Composition.Products

/-!
Sample every local parameter before the presentation. Reordering those
independent draws leaves the complete parameter/proof pairs observable.
-/
namespace Proofs.Products
open Spec OracleComp OracleSpec ENNReal
noncomputable section

variable {n : ℕ} {S Y : Fin n → Type}

abbrev Pack (S Y : Fin n → Type) (i : Fin n) := S i × Y i

def zip (s : ∀ i, S i) (y : ∀ i, Y i) : ∀ i, Pack S Y i := fun i => (s i,y i)

def together (params : ∀ i, ProbComp (S i)) (run : ∀ i, S i → ProbComp (Y i)) :=
  samples (Y := Pack S Y) (fun i => do
    let a ← params i
    Prod.mk a <$> run i a)

def separate (params : ∀ i, ProbComp (S i)) (run : ∀ i, S i → ProbComp (Y i)) :
    ProbComp (∀ i, Pack S Y i) := do
  let s ← samples params
  zip s <$> samples (fun i => run i (s i))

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
    simp only [together,separate,nil,pure_bind,map_pure]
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
    rw [together,cons,separate,cons]
    simp only [bind_assoc,bind_map_left]
    refine EvalDistEq.bind_right _ fun z => ?_
    have swap := EvalDistEq.bind_bind_swap (run 0 z) (samples a)
      (fun u t => Fin.cons (α := Pack S Y) (z,u) <$>
        (zip (Y := y) t <$> samples (fun i => b i (t i))))
    refine EvalDistEq.trans ?_ (swap.trans ?_)
    · refine EvalDistEq.bind_right _ fun u => ?_
      have eq := tail.map (Fin.cons (α := Pack S Y) (z,u))
      rw [separate,map_bind] at eq
      exact eq
    · refine EvalDistEq.bind_right _ fun t => ?_
      rw [cons]
      simp only [map_bind,Fin.cons_zero,Fin.cons_succ,Functor.map_map,zip_cons]
      rfl


variable {T V H W : Type}

/-- Move the preparation under the common setup before the independent
local packages. The release function retains both setups and both outputs. -/
theorem schedule (draw : ProbComp T) (headSetup : ProbComp H)
    (tailSetup : ∀ i, ProbComp (S i))
    (headRun : T → H → ProbComp W) (tailRun : T → ∀ i, S i → ProbComp (Y i))
    (emit : T → H × W → (∀ i, Pack S Y i) → V) :
    (do
      let h ← headSetup
      let s ← samples tailSetup
      let r ← draw
      let w ← headRun r h
      let y ← samples (Y := Y) (fun i => tailRun r i (s i))
      pure (emit r (h,w) (zip s y))) =ᵈ (do
      let r ← draw
      let hw ← (headSetup >>= fun h => Prod.mk h <$> headRun r h)
      emit r hw <$> together tailSetup (tailRun r)) := by
  let k := fun (h : H) (s : ∀ i, S i) r => do
    let w ← headRun r h
    let y ← samples (Y := Y) (fun i => tailRun r i (s i))
    pure (emit r (h,w) (zip s y))
  refine (EvalDistEq.bind_right headSetup (fun h =>
    EvalDistEq.bind_bind_swap (samples tailSetup) draw (k h))).trans ?_
  refine (EvalDistEq.bind_bind_swap headSetup draw
    (fun h r => samples tailSetup >>= fun s => k h s r)).trans ?_
  refine EvalDistEq.bind_right draw fun r => ?_
  rw [bind_assoc]
  refine EvalDistEq.bind_right headSetup fun h => ?_
  rw [bind_map_left]
  refine (EvalDistEq.bind_bind_swap (samples tailSetup) (headRun r h)
    (fun s w => do
      let y ← samples (Y := Y) (fun i => tailRun r i (s i))
      pure (emit r (h,w) (zip s y)))).trans ?_
  refine EvalDistEq.bind_right _ fun w => ?_
  have step := (params_first tailSetup (tailRun r)).symm.map (emit r (h,w))
  rw [separate,map_bind] at step
  simpa only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def] using step

end
end Proofs.Products
