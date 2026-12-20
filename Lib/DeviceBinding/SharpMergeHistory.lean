-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergeSingle
import DeviceBinding.SharpMergeClient

/-! A held credential and one public simulator for the whole adaptive observation history, including old and repeated replies and every failed attempt. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Exposure (Steps Tbl)
open Socket.Credential.Exposure (play serve)
variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    [DecidableEq (Address L N D)] {S : Type} (a : Steps L N D k S) (s : S)
    (t : Tbl L N D) (x : BLSScalar) (w : Honest.Credential L)

noncomputable def publicHistory (seen : Fin D → BLSScalar) (name : BlsG1) :=
  play (serve (fun i u => simulate p i hash pm cyclic u seen name)) a s t

theorem adaptive (ok : Valid p pm w x) (n : ℕ) (size : CacheSize t n) :
    Session.tv (play (serve (Exposure.actual p hash pm cyclic x w)) a s t)
      (publicHistory p hash pm cyclic a s t (Privacy.revealed p w) (nym p pm w)) ≤
      price a n := by
  refine Socket.Credential.Exposure.adaptive _ _ _ _ ?_
    (Exposure.growth p hash pm cyclic x w) _ _ _ _ size
  apply Socket.Credential.Exposure.liftCall
  intro i u j sz
  exact single p i hash pm cyclic w u x ok j sz

end DeviceBinding.SharpVec.WithPm.OnePass
