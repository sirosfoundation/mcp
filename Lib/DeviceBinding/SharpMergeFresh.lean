-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergeSingle

/-! The single-attempt program is exact at an empty table. It also agrees on any prior for which no supported preparation can contact an old cell. -/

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
variable [DecidableEq (Address L N D)] (t : Exposure.Tbl L N D)
local notation "T" => (fun j => t (Sum.inr j))
local notation "U" => (fun j => t (Sum.inl j))
local notation "Y" => Privacy.revealed p w
local notation "ny" => nym p pm w

theorem clearPrior (x : BLSScalar) (ok : Valid p pm w x)
    (disjoint : ∀ z ∈ support (draws p), ¬contact p i hash pm cyclic w z t) :
    Exposure.actual p hash pm cyclic x w i t =ᵈ simulate p i hash pm cyclic t Y ny := by
  let : MeasurableSpace (Show.Record L N D k) := ⊤
  let : MeasurableSpace (Exposure.Reading L N D k) := ⊤
  apply Session.eq_of_zero
  rw [measured p i hash pm cyclic w t x ok,simulate]
  exact (Independent.distance_map (emit p i hash pm ny) _ _).trans
    ((recordBound p i hash pm cyclic w t x ok).trans
      (prEvent_eq_zero_of_forall_mem_support _ _ disjoint).le)

theorem fromEmpty (x : BLSScalar) (ok : Valid p pm w x) :
    Exposure.actual p hash pm cyclic x w i (fun _ => none) =ᵈ
      simulate p i hash pm cyclic (fun _ => none) Y ny := by
  apply clearPrior p i hash pm cyclic w _ x ok
  rintro z _ ⟨_,bad,_⟩
  contradiction

end DeviceBinding.SharpVec.WithPm.OnePass
