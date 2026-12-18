-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorRead
import DeviceBinding.SharpPriorDistance

/-! A common postprocessing preserves the full comparison including
all lookup replies and both issuer attempts. A simulator timeout
remains visible and distinct from a stop of the honest client. -/

namespace DeviceBinding.SharpDate.Privacy.ReadList
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Sampled Honest.Online Keyed Keyed.Live _root_.DeviceBinding.SharpDate.Profile
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw I : Type} [DecidableEq Address] (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw) (index : Cover.Metadata) (path : Lookups.ListAt)

noncomputable def commonAudit (t : ℕ) : ProbComp (ReadOut Raw) :=
  common draw reg r i j index path t >>= withAudit r.hash

variable (m : ℕ) (sound : Cover.Sound index)
    (size : ∀ p, (path p).toFinset.card ≤ m)
    (left : admitted reg (Prefix.scope r (fun _ => none)) i)
    (right : admitted reg (Prefix.scope r (fun _ => none)) j)
include left right

local notation "A" => readAudit draw reg r i j path
local notation "S" => commonAudit draw reg r i j index path

theorem common_audit_distance (t : ℕ) (side : Bool) :
    tv (A side) (S t) =
      tv (keepBoth <$> AfterKey.both draw reg (Lookups.read path) r i j side)
        (common draw reg r i j index path t) :=
  Common.Prior.augment_law (withAudit r.hash) forgetAudit (withAudit_first r.hash)
    (readAudit_law draw reg r i j path left right side) (common draw reg r i j index path t)

include sound size

theorem common_audit_bound (t : ℕ) (side : Bool) :
    tv (A side) (S t) ≤ Supplied.timeoutFee m t :=
  (common_audit_distance draw reg r i j index path left right t side).trans_le
    (common_bound draw reg r i j index path m sound size left right t side)

theorem common_audit_dyadic (k : ℕ) :
    (A false =ᵈ A true) ∧
    ∀ side, tv (A side) (S ((m+1)^3*k)) ≤ ((2 : ℝ≥0∞)^k)⁻¹ := by
  refine ⟨readAudit_eq draw reg r i j path left right,fun side => ?_⟩
  exact (common_audit_distance draw reg r i j index path left right _ side).trans_le
    ((common_dyadic draw reg r i j index path m sound size left right k).2 side)

end DeviceBinding.SharpDate.Privacy.ReadList
