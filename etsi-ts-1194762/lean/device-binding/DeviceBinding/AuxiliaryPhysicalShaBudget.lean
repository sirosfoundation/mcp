-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryPhysicalReport
import DeviceBinding.ShakeForkPublicBudget

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork

/-- The SHA budget of the two-pass client includes signing-message hashes
and every primitive call inside XMD. It holds for every adaptive child. -/
theorem physicalReportClient_shaBudget {A B : Type} (wallet : OracleComp Client A)
    (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B) (q₁ q₂ : Nat)
    (original : PFunctor.FreeM.IsChargeBound wallet clientShaCharge q₁)
    (child : ∀ a, PFunctor.FreeM.IsChargeBound (choose a).2 clientShaCharge q₂) :
    PFunctor.FreeM.IsChargeBound (physicalReportClient wallet choose) clientShaCharge (q₁ + q₂) := by
  unfold physicalReportClient
  apply (tapePass_shaCharge _ _ _ original).bind
  rintro ⟨a,memo⟩
  apply PFunctor.FreeM.IsChargeBound.bind (B₂ := 0) _ (fun _ => PFunctor.FreeM.isChargeBound_pure _)
  apply (tapePass_shaCharge _ memo _ (child a)).liftM
  intro t
  rcases t with p | (x | k)
  · change PFunctor.FreeM.IsChargeBound (Client.query (.inl p) : OracleComp Client _)
      clientShaCharge (clientShaCharge _)
    rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
    simp only [Nat.zero_add]
    exact le_rfl
  · change PFunctor.FreeM.IsChargeBound (Client.query (.inr (.inl x)) : OracleComp Client _)
      clientShaCharge (clientShaCharge _)
    rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
    simp only [Nat.zero_add]
    exact le_rfl
  · exact PFunctor.FreeM.isChargeBound_pure _

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
