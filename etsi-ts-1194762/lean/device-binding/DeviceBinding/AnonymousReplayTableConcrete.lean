-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousReplayAddressSpace
import DeviceBinding.AnonymousReplayTableFresh

/-! # The registered reduction's byte encoding realizes the tagged SHA table -/

namespace DeviceBinding.AnonymousEnrollment.ReplayTable
open OracleComp OracleSpec Signing.Table SharedShaXmd

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Inject the full tagged key, so phase separation applies to every
ordinary byte address, regardless of its contents. -/
def addressMap : (Nat × ByteArray) ↪ ByteArray where
  toFun k := replayAddress k.1 k.2
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    exact Prod.ext ((replayAddress_eq_iff i j x y).mp he).1 ((replayAddress_eq_iff i j x y).mp he).2

theorem trialAddressMap_eq (trial : Nat) (selected query : ByteArray) :
    ((trialTag trial selected).trans addressMap) query = routedReplayAddress trial selected query := by
  change replayAddress (if query = selected then trial + 1 else 0) query =
    routedReplayAddress trial selected query
  by_cases same : query = selected <;> simp [same, routedReplayAddress]

variable {A : Type}

/-- The complete tagged SHA schedule has its original memoized law under
one ordinary physical public SHA table. -/
theorem addressMap_uniform_run (P : OracleComp (Spec (Nat × ByteArray) BindingDigest) A) :
    run (fun _ => $ᵗ BindingDigest) (embedProgram addressMap P) (fun _ => none) =
      run (fun _ => $ᵗ BindingDigest) P (fun _ => none) :=
  embedProgram_uniform_run addressMap P

/-- The reserved trial word is independent of every Base reply, even when
its selected byte address depends on the complete Base output. -/
theorem readAdaptiveTrialAfterBase (P : OracleComp Raw A) (trial : Nat) (selected : A → ByteArray) :
    let base := embedProgram (baseTag.trans addressMap) P
    let addr := fun a => replayAddress (trial + 1) (selected a)
    let draw := fun _ : ByteArray => $ᵗ BindingDigest
    (simulateQ (impl draw) (do
      let a ← base
      let w ← Raw.query (.inr (addr a))
      pure (a, w))).run (fun _ => none) =ᵈ
        (do
          let z ← (simulateQ (impl draw) base).run (fun _ => none)
          (fun w => ((z.1, w), Function.update z.2 (addr z.1) (some w))) <$> ($ᵗ BindingDigest)) := by
  intro base addr draw
  apply readFreshAfter draw base addr (fun _ => none)
  rintro ⟨a, table⟩ reached
  have avoided : IsQueryBoundP base (fun q => q = .inr (addr a)) 0 := by
    apply embedProgram_avoids_cell (baseTag.trans addressMap) P
    intro key eq
    change replayAddress 0 key = replayAddress (trial + 1) (selected a) at eq
    have same := ((replayAddress_eq_iff _ _ _ _).mp eq).1
    omega
  exact untouched_of_noQuery draw base (addr a) (fun _ => none) avoided reached

end DeviceBinding.AnonymousEnrollment.ReplayTable
