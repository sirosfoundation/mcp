-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSampleRecovery
import DeviceBinding.SharpHonestPointSampled

/-! Interpretation of the fourth reduction. Dropping the holder coordinate
from freshness requires a separate argument. The same online signing calls
are made whether the program reports a pair or the combined point. -/

namespace DeviceBinding.SharpDate.Keyed.Sample
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest.Online OracleComp OracleSpec ENNReal

variable {Msg St N : Type}

variable (R : Registration Msg) (A : ClientFor Msg)
local notation "F" => projectClient A authOut

def unchanged (_ : Parameters) (out : Option Credential) := out

theorem pair_score :
    authScore R A = R.pairAdv (F) unchanged := rfl

theorem point_score :
    authScore R A =
      R.pointAdv (F) unchanged + R.collisionAdv (F) unchanged :=
  R.sampled_reduction (F) unchanged

theorem authorized_score
    (sep : ∀ p, R.Installed p → Separates p (R.policy p)) :
    authScore R A ≤ R.pointAdv (F) unchanged + R.invalidAdv (F) unchanged :=
  R.sampled_registered (F) unchanged sep

theorem point_budget (p : Parameters) (s : ℕ)
    (bound : IsQueryBoundP (A p) (fun u => u.isRight = true) s) :
    IsQueryBoundP (pointClient (F) unchanged p) (fun u => u.isRight = true) s :=
  point_calls p (F) unchanged s (project_calls p A authOut s bound)

variable (V : Strategy Msg St N) [DecidableEq Address] [SampleableType N]
    (q₂ : ℕ) (limit : Option ℕ)
local notation "B" => reporterAt V q₂ limit
local notation "G" => projectClient (B) authOut

/-- All four terms and the optional point conversion refer to the
concrete algorithms in Sample.recovery, fixed before key generation. -/
theorem budget_split [Fintype N] (q₁ : ℕ) :
    budget R V q₂ limit q₁ =
      fee (Fintype.card N) q₁ q₂ limit +
        (keyScore R B + (zeroScore R B + (relationScore R B +
          (R.pointAdv G unchanged + R.collisionAdv G unchanged)))) := by
  rw [budget,point_score]

/-- If a provider supplies separation only on enrolled inputs, charge
a distinct event for the recovered inputs outside that set. -/
theorem budget_of_separation [Fintype N] (q₁ : ℕ)
    (sep : ∀ p, R.Installed p → Separates p (R.policy p)) :
    budget R V q₂ limit q₁ ≤
      fee (Fintype.card N) q₁ q₂ limit +
        (keyScore R B + (zeroScore R B + (relationScore R B +
          (R.pointAdv G unchanged + R.invalidAdv G unchanged)))) := by
  unfold budget
  exact add_le_add le_rfl (add_le_add le_rfl
    (add_le_add le_rfl (add_le_add le_rfl (authorized_score R B sep))))

end DeviceBinding.SharpDate.Keyed.Sample
