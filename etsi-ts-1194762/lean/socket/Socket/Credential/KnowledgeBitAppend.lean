-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.KnowledgeBits

/-! # Uniform input for the auxiliary setup and original prover

Use one genuinely uniform string, divided into independent setup
and prover parts. Reconstruct only the setup part. The original
prover's string goes to the local reader in full. -/

namespace Socket.Credential.Individual.BitTape

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {T : Type}

def divide (k n : ℕ) : Bits (k+n) ≃ Bits k × Bits n :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem independent (k n : ℕ) :
    divide k n <$> ($ᵗ Bits (k+n)) =ᵈ
      (do let s ← $ᵗ Bits k
          let t ← $ᵗ Bits n
          pure (s,t)) := by
  rw [← SampleableType.uniformSample_prod_eq_bind]
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective (divide k n).bijective

def transparent (n : ℕ) (g : Bits n → T) (back : T → Bits n) : Code T where
  length := n
  encode := g
  restore t := pure (back t)

theorem transparent_exact (n : ℕ) (g : Bits n → T) (back : T → Bits n)
    (inv : Function.LeftInverse back g) (p : ProbComp T)
    (draw : p =ᵈ g <$> ($ᵗ Bits n)) :
    fee (transparent n g back) p = 0 := by
  apply exact_fee
  refine EvalDistEq.trans (draw.bind_left _) ?_
  simp only [bind_assoc,transparent,generated,inv _,map_eq_bind_pure_comp,
    Function.comp_def,pure_bind]
  rfl

variable (k : Code T) (n : ℕ)
local notation "split" => (divide k.length n)

def append : Code (T × Bits n) where
  length := k.length + n
  encode z := (k.encode (split z).1,(split z).2)
  restore y := (fun s => (split).symm (s,y.2)) <$> k.restore y.1

def extend (z : T × Bits k.length) :
    ProbComp ((T × Bits n) × Bits (k.length+n)) :=
  (fun t => ((z.1,t),(split).symm (z.2,t))) <$> ($ᵗ Bits n)

def paired (p : ProbComp T) : ProbComp (T × Bits n) := do
  let t ← p
  Prod.mk t <$> ($ᵗ Bits n)

theorem original :
    generated (append k n) =ᵈ generated k >>= extend k n := by
  let f := fun y : Bits k.length × Bits n => ((k.encode y.1,y.2),(split).symm y)
  have H := (independent k.length n).map f
  simp only [Functor.map_map,f,Equiv.symm_apply_apply,map_bind,map_pure] at H
  simp only [generated,append,extend,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  simp only [map_eq_bind_pure_comp,Function.comp_def] at H
  exact H

theorem restored (p : ProbComp T) :
    rebuilt (append k n) (paired n p) =ᵈ rebuilt k p >>= extend k n := by
  simp only [rebuilt,paired,append,extend,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,pure_bind]
  refine EvalDistEq.bind_right p fun t => ?_
  exact EvalDistEq.bind_bind_swap _ _ _

theorem append_fee (p : ProbComp T) :
    fee (append k n) (paired n p) ≤ fee k p := by
  let : MeasurableSpace ((T × Bits n) × Bits (append k n).length) := ⊤
  exact (measureETVDist_congr (restored k n p) (original k n)).trans_le
    (Session.postprocess _ _ (extend k n))

end Socket.Credential.Individual.BitTape
