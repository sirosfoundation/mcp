-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FourWalletContext
import DeviceBinding.FourWalletVector

/-! # Consistency of the static four-entry wallet assumptions

The model uses constant hash callbacks to witness simultaneous satisfiability.
It gives no cryptographic interpretation of the hashes or the issuer setup. -/

namespace DeviceBinding.AcceptedTranscript.FourWallet

open Socket

/-- At most one of the two domains can cancel the signed point. -/
private theorem signableDomain (gen : SigGens BlsG1 6) (m : Fin 6 → BLSScalar)
    (nonzero : gen.Q1 ≠ 0) : ∃ domain : BLSScalar, Bm gen domain m ≠ 0 := by
  by_cases zero : Bm gen 0 m = 0
  · refine ⟨1, fun one => nonzero ?_⟩
    have same := one.trans zero.symm
    unfold Bm at same
    simpa only [one_smul, zero_smul] using add_left_cancel (add_right_cancel same)
  · exact ⟨0, zero⟩

/-- For any registered generators passing the static checks there exists
one signable credential with a fixed nonzero digest. The same scalar callback
answers both domain and scope reads, even if the addresses were equal. -/
theorem signableModel (bp₁ : BlsG1) (bp₂ : BlsG2) (gen : SigGens BlsG1 6) (ped : PedGens BlsG1)
    (bpRead : readBlsG1 false (bytes pseudonymBasePointOctets) = some bp₁)
    (bp_ne : bp₂ ≠ 0)
    (cyclic : Function.Bijective (fun u : BLSScalar => u • ped.Y1))
    (distinct : ((gen.Q1 :: List.ofFn gen.H).all (fun point => point != 0 && point != gen.P1)) = true ∧
      (gen.Q1 :: List.ofFn gen.H).Nodup) :
    ∃ p : Parameters, ∃ d : {s : P256Scalar // s ≠ 0}, ∃ e : BLSScalar,
      e ≠ 0 ∧ p.x + e ≠ 0 ∧ Bm p.gen p.domain (messages d) ≠ 0 ∧ p.digest = (fun _ => 1) := by
  have bp₁_ne : bp₁ ≠ 0 := fun eq => (readBlsG1_checked bpRead).2.1 rfl (congrArg Subtype.val eq)
  have q : gen.Q1 ≠ 0 := by
    have checked := List.all_eq_true.mp distinct.1 gen.Q1 List.mem_cons_self
    exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp checked).1
  let d : {s : P256Scalar // s ≠ 0} := ⟨1, one_ne_zero⟩
  obtain ⟨domain, nonzero⟩ := signableDomain gen (messages d) q
  let p : Parameters := {
    x := 1
    bp₂ := bp₂
    x_ne := one_ne_zero
    bp_ne := bp_ne
    gen := gen
    ped := ped
    cyclic := cyclic
    distinct := distinct
    digest := fun _ => 1
    h2s := fun _ _ => some domain
    h2c := fun _ _ => some ((2 : BLSScalar) • bp₁)
    op := (2 : BLSScalar) • bp₁
    z := domain
    bp₁ := bp₁
    domain := domain
    scopeRead := rfl
    zRead := rfl
    bpRead := bpRead
    op_ne := smul_ne_zero (by decide : (2 : BLSScalar) ≠ 0) bp₁_ne
    op_diff := fun eq => (by decide : (2 : BLSScalar) ≠ 1)
      (smul_left_injective BLSScalar bp₁_ne (eq.trans (one_smul BLSScalar bp₁).symm))
    domainRead := rfl }
  exact ⟨p, d, 1, one_ne_zero, (by decide : (1 : BLSScalar) + 1 ≠ 0), nonzero, rfl⟩

end DeviceBinding.AcceptedTranscript.FourWallet
