-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PMDirect

/-! # Exact law of the alternative polynomial mask

Recording the original scalar along with the corrected mask gives a
bijection. Every mask with nonzero polynomial therefore has exactly
the same multiplicity. There is no rejection step in the sampler. -/

namespace DeviceBinding.PMDirect

open Pseudonym OracleComp

variable {F : Type} [Field F] {k : ℕ} (h : 1 ≤ k) (z : F)

abbrev Allowed (k : ℕ) (z : F) := {a : Openings F k // value z a ≠ 0}

theorem correct_same (a : Openings F k) :
    correct h z a (value z a) = a := by
  rw [correct, sub_self]
  change a + Pi.single (⟨0,h⟩ : Fin k) (0 : F × F) = a
  rw [Pi.single_zero,add_zero]

theorem correct_twice (a : Openings F k) (u v : F) :
    correct h z (correct h z a u) v = correct h z a v := by
  rw [correct, adjusted, correct, correct]
  rw [add_assoc, ← Pi.single_add]
  have sum : (u - value z a,(0 : F)) + (v-u,0) = (v - value z a,0) := by
    ext <;> simp
  rw [sum]

def encode (r : Coins F k) : Allowed k z × F :=
  (⟨mask h z r,by rw [mask,adjusted]; exact r.1.ne_zero⟩,value z r.2)

def decode (v : Allowed k z × F) : Coins F k :=
  (Units.mk0 (value z v.1.val) v.1.property,correct h z v.1.val v.2)

def maskEquiv : Coins F k ≃ Allowed k z × F where
  toFun := encode h z
  invFun := decode h z
  left_inv r := by
    apply Prod.ext
    · apply Units.ext
      change value z (correct h z r.2 (r.1 : F)) = (r.1 : F)
      exact adjusted _ _ _ _
    · change correct h z (correct h z r.2 (r.1 : F)) (value z r.2) = r.2
      rw [correct_twice,correct_same]
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      change correct h z (correct h z v.1.val v.2) (value z v.1.val) = v.1.val
      rw [correct_twice,correct_same]
    · exact adjusted _ _ _ _

theorem uniform [SampleableType (Coins F k)] [SampleableType (Allowed k z)] [SampleableType F] :
    mask h z <$> ($ᵗ Coins F k) =ᵈ Subtype.val <$> ($ᵗ Allowed k z) := by
  have E := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (maskEquiv h z).bijective).map (fun v => v.1.val)
  rw [Functor.map_map,SampleableType.uniformSample_prod_eq_bind] at E
  refine E.trans ?_
  rw [map_bind,map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right _ fun a => ?_
  simp only [map_bind,map_pure]
  exact EvalDistEq.bind_const _ _

end DeviceBinding.PMDirect
