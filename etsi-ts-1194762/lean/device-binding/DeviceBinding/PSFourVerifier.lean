-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourSetting

/-! # Acceptance and exact verifier answers

Erasing the mixed padding in the first three slots recovers the
three original verifiers. The last check is the canonical mixed
device verifier. The cost of learning a decoration is accounted
for separately from the acceptance test. -/

namespace DeviceBinding.PSFour.Setup

open Star Socket Socket.Credential AcceptedTranscript CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {L N D k limbs : ℕ} {Msg Tom : Type} {cfg : TransferConfig}
    (S : Setup L N D k limbs Msg Tom cfg) {profile : Profile}
variable [AddCommGroup Tom] [Module TomScalar Tom]
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Decor" => S.Output (profile := profile)

local notation "V" => S.setting (profile := profile) e
local notation "prev" => S.C.setting e

theorem challenged (o : Decor) (i : Fin 4) :
    ((V).fs i).chal ((V).stmt i o) ((V).proof i o) = o.2 i := by
  fin_cases i <;> rfl

variable [DecidableEq (MixedChallenge profile limbs cfg.reps cfg.bc)]

theorem answers (o : Decor) (a : Fin 4 → Answer) (h : (V).accepts o a = true) :
    S.Coherent o.1 ∧ o.2 = a := by
  obtain ⟨hok,rest⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨(S.coherent o.1).mp hok,?_⟩
  funext i
  have E := List.all_eq_true.mp rest i (List.mem_finRange i)
  exact (S.challenged e o i).symm.trans (of_decide_eq_true (Bool.and_eq_true_iff.mp E).2)

theorem scalarAccepts (o : Decor) (i : Fin 3) :
    ((V).fs i.castSucc).accepts ((V).stmt i.castSucc o) ((V).proof i.castSucc o) (o.2 i.castSucc) =
    ((prev).fs i).accepts ((prev).stmt i (S.scalar o)) ((prev).proof i (S.scalar o))
      (o.2 i.castSucc).1 := by
  have E := compactFSWithPadding_accepts (Equiv.refl Answer)
    ((prev).fs i) ((prev).stmt i (S.scalar o)) ((prev).proof i (S.scalar o)) (o.2 i.castSucc)
  fin_cases i <;> exact E

def deviceAccepts (o : S.Packet) (a : Answer) : Prop :=
  (mixedDeviceFS S.order S.messageHash S.C.pg S.G S.H profile limbs cfg).accepts
    (S.codec.nativeStatement o.message cfg.bx)
    (S.codec.toMixed o.message (CredentialDevice.body S.codec S.device o a)) a = true

theorem deviceAccepts_iff (o : Decor) :
    ((V).fs 3).accepts ((V).stmt 3 o) ((V).proof 3 o) (o.2 3) = true ↔
      S.deviceAccepts o.1 (o.2 3) :=
  iff_of_eq (congrArg (· = true) (CredentialDevice.native S.codec S.device S.order
    S.messageHash S.C.pg S.G S.H o.1 (o.2 3) (o.2 3)))

theorem accepts (o : Decor) (a : Fin 4 → Answer) :
    (V).accepts o a = true ↔
      S.Coherent o.1 ∧ o.2 = a ∧
      (prev).accepts (S.scalar o) (fun i => (a i.castSucc).1) = true ∧
      S.deviceAccepts o.1 (a 3) := by
  constructor
  · intro h
    obtain ⟨coh,rfl⟩ := S.answers e o a h
    have H := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    refine ⟨coh,rfl,?_,(S.deviceAccepts_iff e o).mp (H 3 (List.mem_finRange _))⟩
    refine Bool.and_eq_true_iff.mpr ⟨rfl,List.all_eq_true.mpr ?_⟩
    intro i _
    exact (S.scalarAccepts e o i) ▸ H i.castSucc (List.mem_finRange _)
  · rintro ⟨coh,rfl,prevOk,dev⟩
    refine Bool.and_eq_true_iff.mpr ⟨(S.coherent o.1).mpr coh,List.all_eq_true.mpr ?_⟩
    intro i _
    cases i using Fin.lastCases with
    | last => exact (S.deviceAccepts_iff e o).mpr dev
    | cast j =>
      have H := List.all_eq_true.mp (Bool.and_eq_true_iff.mp prevOk).2 j (List.mem_finRange j)
      exact (S.scalarAccepts e o j).trans H

end DeviceBinding.PSFour.Setup
