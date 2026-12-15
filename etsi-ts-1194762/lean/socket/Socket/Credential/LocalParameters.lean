-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AbstractKnowledge

/-! # Giving a local challenger control of its own setup

A local challenge replaces one public parameter sample. The unused
draw is discarded before the prover and readers run. Independence of
the remaining draws is conditional on the common public setup. -/

namespace Socket.Credential.Independent

open OracleComp OracleSpec ENNReal

variable {n : ℕ} {S : Fin n → Type}

private theorem replaceHead {S : Fin (n+1) → Type}
    (a x : S 0) (t : ∀ i : Fin n, S i.succ) :
    Function.update (Fin.cons (α := S) a t) 0 x = Fin.cons (α := S) x t := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Function.update_self,Fin.cons_zero]
  | succ i => rw [Function.update_of_ne (Fin.succ_ne_zero i),Fin.cons_succ,Fin.cons_succ]

private theorem replaceTail {S : Fin (n+1) → Type}
    (a : S 0) (i : Fin n) (x : S i.succ) (t : ∀ j : Fin n, S j.succ) :
    Function.update (Fin.cons (α := S) a t) i.succ x =
      Fin.cons (α := S) a (Function.update t i x) := by
  funext j
  cases j using Fin.cases with
  | zero => rw [Function.update_of_ne (Fin.succ_ne_zero i).symm,Fin.cons_zero,Fin.cons_zero]
  | succ j =>
    by_cases h : j = i
    · subst j
      rw [Function.update_self,Fin.cons_succ,Function.update_self]
    · rw [Function.update_of_ne (mt Fin.succ_inj.mp h),Fin.cons_succ,Fin.cons_succ,
        Function.update_of_ne h]

/-- Independently resample one coordinate of the product. -/
theorem resample (s : ∀ i, ProbComp (S i)) (i : Fin n) :
    (do let v ← packages s
        (fun x => Function.update v i x) <$> s i) =ᵈ packages s := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [packages,bind_assoc]
    cases i using Fin.cases with
    | zero =>
      simp only [bind_map_left,replaceHead]
      refine EvalDistEq.trans (EvalDistEq.bind_const _ _) ?_
      simp only [map_eq_bind_pure_comp,Function.comp_def]
      exact EvalDistEq.bind_bind_swap _ _ _
    | succ i =>
      refine EvalDistEq.bind_right _ fun a => ?_
      have h := (ih (fun j => s j.succ) i).map (Fin.cons (α := S) a)
      rw [map_bind] at h
      simp only [bind_map_left,replaceTail,Functor.map_map] at *
      exact h

theorem install_parameter (s : ∀ i, ProbComp (S i)) (i : Fin n) :
    (do let x ← s i
        (fun v => Function.update v i x) <$> packages s) =ᵈ packages s := by
  refine EvalDistEq.trans ?_ (resample s i)
  simp only [map_eq_bind_pure_comp,Function.comp_def]
  exact EvalDistEq.bind_bind_swap _ _ _



end Socket.Credential.Independent

namespace Socket.Credential.Disclosure.Abstract

open Independent OracleComp OracleSpec ENNReal

variable {F R U G PK A Context T : Type} {L N P : ℕ}
    (X : Request F PK A Context L N P) (c : Commitment F R U G)
    {S Y : Fin (P+1) → Type}
    (d : System (R := R) (G := G) (U := U) X S Y)
    (b : Prover U G PK T N S Y) (i : Fin (P+1))

structure LocalView (R U G : Type) (S Y : Fin (P+1) → Type) (i : Fin (P+1)) where
  common : U
  param : S i
  key : PK
  commitments : Fin N → G
  proof : Y i
  opening : Option (Evidence X R i)

def observe (z : Original U G PK T N S Y × Option (Evidence X R i)) :
    LocalView X R U G S Y i :=
  ⟨z.1.common,z.1.params i,z.1.key,z.1.vector,z.1.proofs i,z.2⟩

def localGame (r : Reader X R U T S i) :
    ProbComp (LocalView X R U G S Y i) := do
  let u ← c.setup
  let h ← d.params u i
  let aux ← packages (d.params u)
  let full := Function.update aux i h
  let t ← b.coins
  let out := b.prove u full t
  let e ← r u full t
  pure ⟨u,h,out.1,out.2.1,out.2.2 i,e⟩

def badView (v : LocalView X R U G S Y i) :=
  checks X d v.common v.key i v.param v.commitments v.proof ∧
    ¬ Correct X c v.common v.key v.commitments i v.opening

theorem localGame_law (r : Reader X R U T S i) :
    localGame X c d b i r =ᵈ observe X i <$> trial X c d b i r := by
  simp only [localGame,trial,original,originalAt,bind_assoc,pure_bind,map_bind,Functor.map_map]
  refine EvalDistEq.bind_right _ fun u => ?_
  let finish := fun (s : ∀ j, S j) => do
    let t ← b.coins
    let out := b.prove u s t
    let e ← r u s t
    pure (⟨u,s i,out.1,out.2.1,out.2.2 i,e⟩ : LocalView X R U G S Y i)
  have h := (install_parameter (d.params u) i).bind_left finish
  simp only [bind_assoc,bind_map_left,finish,Function.update_self] at h
  simp only [map_eq_bind_pure_comp,Function.comp_def]
  exact h

noncomputable def localAdvantage (r : Reader X R U T S i) : ℝ≥0∞ :=
  Pr{let v ← localGame X c d b i r}[badView X c d i v]

theorem localAdvantage_eq (r : Reader X R U T S i) :
    localAdvantage X c d b i r = error X c d b i r := by
  rw [localAdvantage,(localGame_law X c d b i r).prEvent_eq,prEvent_map]
  rfl

variable [DecidableEq F]

/-- A local theorem for each projection suffices. The resulting
binding client is the one built from the chosen readers. The joint
experiment retains the entire original, before any acceptance test. -/
theorem composedKnowledge (loss : Fin (P+1) → ℝ≥0∞)
    (each : ∀ j, ∃ r : Reader X R U T S j, localAdvantage X c d b j r ≤ loss j) :
    ∃ e : Readers X R U T S,
      (Prod.fst <$> joint X c d b e =ᵈ original X c d b) ∧
      Pr{let z ← joint X c d b e}[accepts X d z.1 ∧
        ¬ Returned X c z.1.common z.1.key z.1.vector z.2] ≤
        (∑ j, loss j) + bindingAdvantage X c d b e := by
  choose e ok using each
  obtain ⟨law,h⟩ := knowledge X c d b e
  refine ⟨e,law,h.trans (add_le_add (Finset.sum_le_sum ?_) le_rfl)⟩
  intro j _
  rw [← localAdvantage_eq]
  exact ok j

end Socket.Credential.Disclosure.Abstract
