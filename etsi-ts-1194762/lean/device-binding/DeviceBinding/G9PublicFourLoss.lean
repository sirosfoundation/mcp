-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicFourJoint


namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour
open OracleComp OracleSpec SharedShaXmd AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open DeviceBinding.PublicRounds ENNReal Star
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000


/-- A fixed outside table need not supply any second challenge at
all. This configuration is a pointwise test, not a probability estimate
for an independently sampled SHAKE oracle. -/
theorem constantShake_full (cfg : DeviceConfig) (d : Prefix128) (H : PublicSHA) (k : LogicalDeviceKey) :
    badRoots {cfg with shake := fun _ => d} H k = Fintype.card BindingDigest := by
  let cfg' : DeviceConfig := {cfg with shake := fun _ => d}
  have eq (w : BindingDigest) : goodRoot cfg' H k w = false := by
    unfold goodRoot
    apply decide_eq_false
    intro compat
    obtain ⟨i,diff,_⟩ := compat.2.2.2
    exact diff rfl
  change (Finset.univ.filter fun w => goodRoot cfg' H k w = false).card = _
  rw [Finset.filter_true_of_mem (fun w _ => eq w),Finset.card_univ]

/-- Every legal device pivot preserves the exact inner SHA read,
regardless of what value replaces the root. -/
theorem substitute_message (H : PublicSHA) (x : DeviceFrame) (w : BindingDigest) :
    substitute H x.key w x.key.1 = H x.key.1 := by
  exact Function.update_of_ne (deviceMessageAddress_ne_binding _ _ _ _ _) ..

theorem substitute_root (H : PublicSHA) (x : DeviceFrame) (w : BindingDigest) :
    fixedRoot (substitute H x.key w) x.key = w := by
  unfold fixedRoot
  rw [substitute_message]
  exact Function.update_self ..

variable {b n : ℕ} {A : Type} (C : Cover b) (number : Coordinate b ≃ Fin n)
  (outside : PublicSHA) (msg : A → Fin 3 → ByteArray) (dev : A → DeviceFrame)
  (s : Selection C outside dev) (P : OracleComp RawSHA A) (score : A → Bool)
  (cfg : DeviceConfig) (cut : ℕ)

/-- No condition on the size of the device fibre. All three
exceptions are paid for under the same retained-output law. -/
theorem four_failure_le {q : Nat} (costP : IsQueryBoundP P (fun _ => True) q) :
    let E := joint C number outside msg dev s P score
    Pr{let z ← E}[score z.1.2.1 = true ∧ ¬ Partners C number outside msg dev P score cfg z] ≤
      (((q+4 : ℕ) : ℝ≥0∞) * max bbsFiberBound cut) / Fintype.card BindingDigest +
      Pr{let z ← E}[ScalarCollision C number outside msg z] +
      Pr{let z ← E}[DeviceAlias C number outside dev z] +
      Pr{let z ← E}[score z.1.2.1 = true ∧ Heavy C number outside dev cfg cut z] := by
  intro E
  let sc := ScalarCollision C number outside msg
  let al := DeviceAlias C number outside dev
  let hv := Heavy C number outside dev cfg cut
  let lost := fun z : Response n A => score z.1.2.1 = true ∧
    ¬ Partners C number outside msg dev P score cfg z ∧ ¬ sc z ∧ ¬ al z ∧ ¬ hv z
  have bound := (four_first_accepting C number outside msg dev s P score cfg cut costP).2.1
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    ((prEvent_or_le E (fun z => (lost z ∨ sc z) ∨ al z) (fun z => score z.1.2.1 = true ∧ hv z)).trans
      (add_le_add ((prEvent_or_le E (fun z => lost z ∨ sc z) al).trans
        (add_le_add ((prEvent_or_le E lost sc).trans (add_le_add bound le_rfl)) le_rfl)) le_rfl))
  intro z _ h
  by_cases a : sc z
  · exact .inl (.inl (.inr a))
  by_cases b : al z
  · exact .inl (.inr b)
  by_cases c : hv z
  · exact .inr ⟨h.1,c⟩
  exact .inl (.inl (.inl ⟨h.1,h.2,a,b,c⟩))

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour
