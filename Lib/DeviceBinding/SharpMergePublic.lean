-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergeBoth

/-! A single call of the public empty-table simulator produces the new cells. The merge reads only the keys recovered from that simulated internal record. -/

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
local notation "Z" => Show.Record L N D k

noncomputable def emit (name : BlsG1) (z : Z) :=
  Exposure.project (visible p i hash pm name z)

noncomputable def simulate (seen : Fin D → BLSScalar) (name : BlsG1) :
    ProbComp (Exposure.Reading L N D k) :=
  emit p i hash pm name <$> (restore p i hash pm T U name <$>
    simulator p i hash pm cyclic (fun _ => none) (fun _ => none) seen name)

theorem fresh (x : BLSScalar) (ok : Valid p pm w x) :
    simulator p i hash pm cyclic (fun _ => none) (fun _ => none)
      (Privacy.revealed p w) (nym p pm w) =ᵈ
    display p i hash pm cyclic w (fun _ => none) (fun _ => none) :=
  (Show.clear p i hash pm cyclic w _ _ x ok (fun _ _ _ => rfl) (fun _ _ => rfl)).symm

theorem measured (x : BLSScalar) (ok : Valid p pm w x) :
    Exposure.actual p hash pm cyclic x w i t =
      emit p i hash pm (nym p pm w) <$> display p i hash pm cyclic w T U := by
  rw [Exposure.actual,observed,Functor.map_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  simp only [Function.comp_apply,emit,score_law p i hash pm cyclic w T U x ok hz]

end DeviceBinding.SharpVec.WithPm.OnePass
