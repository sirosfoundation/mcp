-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryPhysicalReport

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork

abbrev physicalReportSignCall (t : Client.Domain) : Prop :=
  Signing.ReplayAuxiliary.baseCost Sum.isRight t = true

/-- Count the actual signing port in the common client's original and
adaptive replay together. Memo hits and answering SHAKE locally add no
signing calls. The bound also covers unsuccessful passes. -/
theorem physicalReportClient_signBudget {A B : Type} (wallet : OracleComp Client A)
    (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B) (s₁ s₂ : Nat)
    (original : IsQueryBoundP wallet physicalReportSignCall s₁)
    (child : ∀ a, IsQueryBoundP (choose a).2 physicalReportSignCall s₂) :
    IsQueryBoundP (physicalReportClient wallet choose) physicalReportSignCall (s₁ + s₂) := by
  unfold physicalReportClient
  apply isQueryBoundP_bind (tapePass_signBudget _ _ _ original)
  rintro ⟨a,memo⟩ _
  apply isQueryBoundP_bind (m := 0) _ (fun _ _ => isQueryBoundP_pure _ _ _)
  rw [isQueryBoundP_iff_isChargeBound]
  apply ((isQueryBoundP_iff_isChargeBound _ _ _).mp (tapePass_signBudget _ memo _ (child a))).liftM
  intro t
  rcases t with p | (x | k)
  · change PFunctor.FreeM.IsChargeBound (Client.query (.inl p) : OracleComp Client _)
      _ (if physicalReportSignCall (.inl p) then 1 else 0)
    rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
    simp only [Nat.zero_add]
    exact le_rfl
  · change PFunctor.FreeM.IsChargeBound (Client.query (.inr (.inl x)) : OracleComp Client _) _ _
    rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
    simp only [Nat.zero_add]
    exact le_rfl
  · exact PFunctor.FreeM.isChargeBound_pure _

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
