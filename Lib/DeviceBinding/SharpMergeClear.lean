-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergeCharge

/-! Outside the charged event the two restricted tables are clear along this particular preparation. The PM condition holds uniformly over first messages. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (i : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p)
variable (t : Exposure.Tbl L N D)

theorem free (h : ¬contact p i hash pm cyclic w r t) :
    (∀ j, t (.inr (queries p i hash cyclic w r j)) = none) ∧
    (∀ b, t (.inl (pm.payload (statement p i hash pm w r) b)) = none) := by
  constructor
  · intro j
    by_contra bad
    exact h ⟨_,Option.isSome_iff_ne_none.mpr bad,j,rfl⟩
  · intro b
    by_contra bad
    exact h ⟨_,Option.isSome_iff_ne_none.mpr bad,b,rfl⟩

end DeviceBinding.SharpVec.WithPm.OnePass
