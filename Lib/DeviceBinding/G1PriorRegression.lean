-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1PriorWallet

/-! # Empty-history regression for the registered wallet and simulator -/

namespace DeviceBinding.AcceptedTranscript.G1.PublicParameters

open G2

variable {L N U k limbs : Nat} {base : BbsEphRequest limbs N L}
variable {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable {ctx : RegisteredFrameContext base date pm} (pub : PublicParameters ctx U)

private theorem transportTable_empty {n : Nat} {cfg : TransferConfig} (count : n = limbs) :
    transportTable (cfg := cfg) count (fun _ => none) = (fun _ => none) := by
  subst n
  rfl

/-- Starting with no replies gives exactly the original wallet computation,
including the preparation check, aborts, serialized output and final table. -/
theorem walletAfter_empty (w : PrivateCredential L) :
    pub.walletAfter (fun _ => none) w = pub.wallet w := by
  unfold walletAfter wallet
  congr 1
  funext prepared
  rcases prepared with _ | ⟨D, r⟩
  · rfl
  · erw [priorRealNext, transportTable_empty]
    rfl

/-- On an empty input table history preservation is the identity.
The simulator reduces to the original public preparation and projection. -/
theorem simulatorAfter_empty (x : BLSScalar) :
    pub.simulatorAfter (fun _ => none) x = pub.simulator x := by
  have empty : (keepHistory (fun _ => none) : WireObservation limbs base.transfer → _) = id := rfl
  rw [simulatorAfter, empty, id_map, simulator]
  congr 1
  funext prepared
  cases prepared with
  | none => rfl
  | some D =>
    simp only [priorSimNext, priorSimBytes, transportTable_empty]
    rfl

end DeviceBinding.AcceptedTranscript.G1.PublicParameters
