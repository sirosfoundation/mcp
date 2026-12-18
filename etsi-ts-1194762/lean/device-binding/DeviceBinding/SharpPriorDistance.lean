-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorTwoRequests
import DeviceBinding.SharpHonestCommonTimeout

/-! A common randomized postprocessing with a deterministic left inverse preserves statistical distance. This does not require the postprocessing coins to be in the original experiment. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {A B : Type} (f : A → ProbComp B) (forget : B → A)
    (inv : ∀ a, forget <$> f a =ᵈ (pure a : ProbComp A))

include inv

theorem erase (X : ProbComp A) :
    forget <$> (X >>= f) =ᵈ X := by
  rw [map_bind]
  have h : (X >>= fun a => forget <$> f a) =ᵈ (X >>= pure) :=
    EvalDistEq.bind_right X inv
  simpa only [bind_pure] using h

theorem augment (X Y : ProbComp A) :
    tv (X >>= f) (Y >>= f) = tv X Y := by
  let : MeasurableSpace A := ⊤
  refine le_antisymm (postprocess X Y f) ?_
  have h := measureETVDist_congr (erase f forget inv X) (erase f forget inv Y)
  exact h.symm.trans_le (Independent.distance_map forget _ _)

theorem augment_law {Z : ProbComp B} {X : ProbComp A} (h : Z =ᵈ (X >>= f))
    (Y : ProbComp A) : tv Z (Y >>= f) = tv X Y := by
  let : MeasurableSpace B := ⊤
  have self : (Y >>= f) =ᵈ (Y >>= f) := EvalDistEq.rfl
  exact (measureETVDist_congr h self).trans (augment f forget inv X Y)

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
