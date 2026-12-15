-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.DateProjection
import Socket.Credential.ProjectionParts

/-! # The BBS public observation as an optional DATE observation

Draw the signing and proof randomness without filtering. A failed
first message and a rejected response are both silent under this
projection, even though their actual post-attempt caches can differ. -/

namespace DeviceBinding.DateComparison.Six.Transfer

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192


open Session.Replacement
abbrev Attempt := Result BbsDate.Addresses (BbsDate.Packet 6 2 BLSScalar)

def packet (z : Attempt) : Option Atom := do
  let o ← z.1
  pure (o.1.statement.fields.commitments,o.1.dateProof,o.2 1)

variable (p : Parameters) (M : Record) (i : Nonce)

local notation "B" => bb p i
local notation "S" => input p i M 0
local notation "emptyB" => (fun _ : BbsDate.Addresses => (none : Option FieldWord))

theorem finished (X : (B).Single 5) (b : FieldWord)
    (s : BbsDate.Config.Single.BbsReturn 5 2) (d : Payload) :
    packet (X.finish emptyB b s d) = none ∨
      packet (X.finish emptyB b s d) = some (X.stmt.commitments,d) := by
  rcases s with ⟨_|a,_|z⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem uncensored (a : BlsG1) (c : BLSScalar) :
    part packet ((S).rebuilt (DatePm.Ordered.witness p i M a c)
      (recipeBbs p.digest) emptyB) (source p M i) := by
  let w := DatePm.Ordered.witness p i M a c
  unfold BbsDate.Config.Single.rebuilt source
  refine splitDraw _ _ _ _ fun r => ?_
  let v := (S).actual w r
  let X := ((S).route (recipeBbs p.digest) v).install v
  unfold BbsDate.Config.Single.launch
  split
  · have law := X.run_ideal (BbsDate.Config.Single.opened w r) emptyB
      (fun _ => rfl) (fun _ => rfl)
    refine replaceSource _ _ _ _ law ?_
    unfold BbsDate.Config.Single.ideal
    refine ignoreDraw _ _ _ _ fun b => ?_
    refine ignoreDraw _ _ _ _ fun t => ?_
    have eq : points p M r = v := by funext j; fin_cases j <;> rfl
    have same : PSDate.Privacy.date (bb p i).date (bb p i).pg X.ds X.cyclic
        (X.op (BbsDate.Config.Single.opened w r)) = realPart p M i r := by
      unfold realPart
      rw [eq]
      rfl
    rw [same,eq]
    refine splitDraw _ _ _ _ fun d => ?_
    exact report _ _ _ (finished p i X b t d)
  · exact erase _ _ _ rfl

theorem uncensoredSim (aux : IssuerSample BlsG1) :
    part packet ((S).rebuildSim (recipeBbs p.digest) aux emptyB)
      (surrogate p i) := by
  unfold BbsDate.Config.Single.rebuildSim surrogate
  rw [bind_map_left]
  refine splitDraw _ _ _ _ fun r => ?_
  let v := dummy p r
  let X := ((S).route (recipeBbs p.digest) v).install v
  unfold BbsDate.Config.Single.launchSim
  split
  · change part packet (X.withPrior aux emptyB) _
    rw [X.clear_eq emptyB aux (fun _ _ => rfl)]
    unfold BbsDate.Config.Single.simulator
    refine ignoreDraw _ _ _ _ fun b => ?_
    refine ignoreDraw _ _ _ _ fun t => ?_
    have same : PSDate.Privacy.dateSimulator (bb p i).date (bb p i).pg X.ds X.cyclic =
        modelPart p i (dummy p r) := rfl
    rw [same]
    refine splitDraw _ _ _ _ fun d => ?_
    exact report _ _ _ (finished p i X b t d)
  · exact erase _ _ _ rfl

end DeviceBinding.DateComparison.Six.Transfer
