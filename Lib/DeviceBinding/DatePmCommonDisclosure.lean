-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmObserveOverlap
import DeviceBinding.DatePmObserveDisjoint

/-! # One disclosure that works for two messages

For a fixed hidden suffix there is at most one bad value of the
disclosure. Pick from three values to accommodate two suffixes.
There is no conditioning of the issuer's signing draw. -/

namespace DeviceBinding.DatePm
open Socket AcceptedTranscript AcceptedTranscript.FourWallet
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2500000
variable (p : Parameters)

def prependValue (v : Fin 5 → BLSScalar) (d : BLSScalar) : Fin 6 → BLSScalar :=
  Fin.cases d v

theorem singleBad (v : Fin 5 → BLSScalar) (x y : BLSScalar)
    (hx : Bm p.gen p.domain (prependValue v x) = 0)
    (hy : Bm p.gen p.domain (prependValue v y) = 0) : x = y := by
  have H := List.all_eq_true.mp p.distinct.1 (p.gen.H 0)
    (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨0,rfl⟩))
  have nz := bne_iff_ne.mp (Bool.and_eq_true_iff.mp H).1
  have eq := hx.trans hy.symm
  unfold Bm at eq
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun i => prependValue v y i • p.gen.H i)] at eq
  have same : x • p.gen.H 0 = y • p.gen.H 0 :=
    add_right_cancel (add_left_cancel eq)
  by_contra ne
  have nonzero := sub_ne_zero.mpr ne
  have annul : (x-y) • p.gen.H 0 = 0 := by rw [sub_smul,same,sub_self]
  apply nz
  have h := congrArg (fun z => (x-y)⁻¹ • z) annul
  simpa only [smul_smul,inv_mul_cancel₀ nonzero,one_smul,smul_zero] using h

theorem chooseBoth (v w : Fin 5 → BLSScalar) :
    ∃ d : BLSScalar, Bm p.gen p.domain (prependValue v d) ≠ 0 ∧
      Bm p.gen p.domain (prependValue w d) ≠ 0 := by
  by_contra! h
  have two : (0 : BLSScalar) ≠ 2 := by decide
  have one : (1 : BLSScalar) ≠ 2 := by decide
  by_cases hv : Bm p.gen p.domain (prependValue v 0) = 0
  · have a := h 1 (fun e => zero_ne_one (singleBad p v 0 1 hv e))
    have b := h 2 (fun e => two (singleBad p v 0 2 hv e))
    exact one (singleBad p w 1 2 a b)
  · have hw := h 0 hv
    by_cases hn : Bm p.gen p.domain (prependValue v 1) = 0
    · exact two (singleBad p w 0 2 hw (h 2 (fun e => one (singleBad p v 1 2 hn e))))
    · exact zero_ne_one (singleBad p w 0 1 hw (h 1 hn))

end DeviceBinding.DatePm
