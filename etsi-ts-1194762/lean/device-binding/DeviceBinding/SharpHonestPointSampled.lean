-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestPointGame
import DeviceBinding.SharpHonestRegistration

/-! The exact pair-to-point accounting with the issuer sampled first.
All attempts and reports are those of the same public client. The
additional enrollment premise below concerns the recovered input, not
just the keys used on the earlier successful signing calls. -/

namespace DeviceBinding.SharpDate.Honest.Online.Registration
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {Raw Out : Type} (R : Registration Raw)
    (client : Parameters → OracleComp (SignerSpec Raw) Out)
    (read : Parameters → Out → Option Credential)

noncomputable def pairAdv : ℝ≥0∞ :=
  Pr{let z ← R.sampled client}[PairWin (R.parameters z.1) z.1 read z.2]

noncomputable def pointAdv : ℝ≥0∞ :=
  Pr{let z ← R.sampled (pointClient client read)}[PointWin (R.parameters z.1) z.1 z.2]

noncomputable def collisionAdv : ℝ≥0∞ :=
  Pr{let z ← R.sampled client}[CollisionWin (R.parameters z.1) z.1 read z.2]

noncomputable def invalidAdv : ℝ≥0∞ :=
  Pr{let z ← R.sampled client}[
    InvalidWin (R.parameters z.1) z.1 (R.policy (R.parameters z.1)) read z.2]

theorem sampled_reduction :
    R.pairAdv client read = R.pointAdv client read + R.collisionAdv client read := by
  simp only [pairAdv,pointAdv,collisionAdv,sampled,prEvent_bind_eq_tsum,
    prEvent_map,← tsum_add]
  refine tsum_congr fun key => ?_
  rw [← mul_add,exact_reduction]

theorem sampled_registered (sep : ∀ p, R.Installed p → Separates p (R.policy p)) :
    R.pairAdv client read ≤ R.pointAdv client read + R.invalidAdv client read := by
  simp only [pairAdv,pointAdv,invalidAdv,sampled,prEvent_bind_eq_tsum,
    prEvent_map,← tsum_add]
  refine tsum_le_tsum fun key => ?_
  rw [← mul_add]
  exact mul_le_mul' le_rfl (registered_bound _ _ _ _ _ (sep _ (R.installed key)))

theorem sampled_certified (lookup : Parameters → BlsG1 → Option Input)
    (cert : ∀ p, R.Installed p → Certified p (R.policy p) (lookup p))
    (eligible : ∀ z ∈ support (R.sampled client), ∀ w,
      read (R.parameters z.1) z.2.1 = some w → Issued (R.parameters z.1) w z.1 →
        Enrolled (R.policy (R.parameters z.1)) (inputOf (R.parameters z.1) w)) :
    R.pairAdv client read = R.pointAdv client read := by
  have none : R.invalidAdv client read = 0 := by
    rw [invalidAdv,prEvent_eq_zero_iff]
    rintro z hz ⟨w,hw,valid,_,bad⟩
    exact (ineligible_iff _ _ _).mp bad (eligible z hz w hw valid)
  have le := R.sampled_registered client read
    (fun p hp => separates_of_certificate p (R.policy p) (cert p hp))
  rw [none,add_zero] at le
  exact le_antisymm le ((R.sampled_reduction client read).symm ▸ le_self_add)

end DeviceBinding.SharpDate.Honest.Online.Registration
