-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnMixture

/-! # Remove a common stop from the equality of two complete distributions -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 540000
set_option maxRecDepth 8192

open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
private theorem lottery {X : Type} (stop : X) (next : ProbComp X) (test : X → Prop) :
    Pr{let v ← PMDirect.mix BLSScalar stop next}[test v] =
      Pr{let z ← $ᵗ BLSScalar}[z = 0] * Pr{let x ← (pure stop : ProbComp X)}[test x] +
      Pr{let z ← $ᵗ BLSScalar}[z ≠ 0] * Pr{let x ← next}[test x] := by
  classical
  rw [PMDirect.mix,prEvent_bind_eq_tsum,
    prEvent_eq_tsum_ite ($ᵗ BLSScalar) (fun z => z = 0),
    prEvent_eq_tsum_ite ($ᵗ BLSScalar) (fun z => z ≠ 0),
    ← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_right,← tsum_add]
  refine tsum_congr fun z => ?_
  by_cases hz : z = 0
  · simp only [hz,ite_true,ne_eq,not_true_eq_false,ite_false,zero_mul,add_zero]
  · simp only [hz,ite_false,ne_eq,not_false_eq_true,ite_true,zero_mul,zero_add]

/-- Equality under a common extra mask stop implies equality before the
stop. The second branch has strictly positive mass. -/
theorem cancel_mask_coin {X : Type} (stop : X) {x y : ProbComp X}
    (h : PMDirect.mix BLSScalar stop x =ᵈ PMDirect.mix BLSScalar stop y) :
    x =ᵈ y := by
  intro test
  have E := h.prEvent_eq test
  rw [lottery,lottery] at E
  have pos : 0 < Pr{let z ← $ᵗ BLSScalar}[z ≠ 0] := by
    refine (prEvent_pos_iff _ _).mpr ⟨1,?_,one_ne_zero⟩
    simp
  exact (ENNReal.mul_right_inj pos.ne' (prEvent_ne_top _)).mp
    ((ENNReal.add_right_inj (ENNReal.mul_ne_top (prEvent_ne_top _) (prEvent_ne_top _))).mp E)

end DeviceBinding.PSFour.Typed.Six
