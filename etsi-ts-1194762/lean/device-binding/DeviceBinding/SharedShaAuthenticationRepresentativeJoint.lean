-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAuthenticationRepresentativeLazy
import DeviceBinding.SharedShaJointRouter

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec ENNReal SharedShaXmd

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Compare the original score of one chronological late client using the
joint native target router to the specified identity-hash representative
experiment. The joint target table is retained for the whole late client.
The three programming losses include the return from that joint simulation
to the ordinary table, where the alias and replay signing bounds apply. -/
theorem jointTargets_lateOriginal_le_lazyIdentityRepresentative {limbs reps : Nat}
    (fits : limbs * reps ≤ 65536) (secret : P256Scalar) (hSecret : secret ≠ 0)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray)
    (qOriginal qReplays qReplaySign : Nat)
    (hOriginal : PFunctor.FreeM.IsChargeBound
      (client.original (secret • p256Generator)) clientShaCharge qOriginal)
    (hReplays : ∀ state, PFunctor.FreeM.IsChargeBound
      (client.replays (secret • p256Generator) state) clientShaCharge qReplays)
    (hSigns : ∀ state, IsQueryBoundP (client.replays (secret • p256Generator) state)
      (fun t => physicalSignCost t = true) qReplaySign) :
    let Q := secret • p256Generator
    let q := qOriginal + qReplays + 1
    let trial := Signing.Table.run (fun _ => $ᵗ Word48)
      (JointRouter.jointClient limbs reps (lateProgram secret shake client fallback) (fun _ => none))
      (fun _ => none)
    let strong := (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      (lazyRepresentativeAdversary shake client fallback (fun _ => none) Q)).run []
    Pr{let z ← trial}[∃ out, z.1 = some out ∧ observedOriginalWin secret out] ≤
      Pr{let z ← strong}[Signing.StrongWin p256XModOrder p256Generator Q id z.2 z.1.1 z.1.2] +
        ((q * (q - 1) / 2 : Nat) : ℝ≥0∞) * (2 * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        3 * ((q : ℝ≥0∞) * stageLoss (4 * q) 0) + qReplaySign * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  intro Q q trial strong
  have hq := lateProgram_sha_budget secret shake client fallback qOriginal qReplays hOriginal hReplays
  have covers : Covers (∅ : Finset ByteArray) (fun _ => none) := fun _ impossible => (impossible rfl).elim
  have hop := (JointRouter.publicSha_jointTargets fits (lateProgram secret shake client fallback)
    q hq (fun _ => none) ∅ covers (observedOriginalWin secret)).2
  simp only [Finset.card_empty, Nat.zero_add] at hop
  have ordinary := lateProgram_original_le_lazyIdentityRepresentative secret hSecret shake client fallback
    qOriginal qReplays qReplaySign hOriginal hReplays hSigns
  refine hop.trans ((add_le_add ordinary le_rfl).trans_eq ?_)
  let bias : ℝ≥0∞ := (q : ℝ≥0∞) * stageLoss (4 * q) 0
  let aliases : ℝ≥0∞ := ((q * (q - 1) / 2 : Nat) : ℝ≥0∞) * (2 * (2 ^ 256 : ℝ≥0∞)⁻¹)
  let nonce : ℝ≥0∞ := qReplaySign * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))
  let win := Pr{let z ← strong}[Signing.StrongWin p256XModOrder p256Generator Q id z.2 z.1.1 z.1.2]
  change win + aliases + 2 * bias + nonce + bias = win + aliases + 3 * bias + nonce
  have three : 3 * bias = 2 * bias + bias := by
    rw [show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul, one_mul]
  rw [three]
  ac_rfl

end DeviceBinding.SharedShaReplay
