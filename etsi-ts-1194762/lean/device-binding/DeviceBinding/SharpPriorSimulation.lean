-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorScreen
import DeviceBinding.SharpPriorFill

/-! The same time-limited public presentation simulator runs after the two genuine signing attempts. Retaining the full output makes the marker extension an exact equality of distances, also when a simulator times out. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type}
section Fixed
variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Table)
    [DecidableEq Address] (side : Bool)
    (setup : Setup p x) (left : Cleared p d policy i) (right : Cleared p d policy j)
local notation "A" => auditReal p d hash cyclic x policy i j nonce initial side
local notation "O" => real p d hash cyclic x policy i j nonce initial side
include setup left right

theorem fixed_distance (Y : ProbComp (Capped.Shown Raw)) :
    tv (record <$> A) (Y >>= append hash) = tv (Capped.embed <$> O) Y :=
  augment_law (append hash) Prod.fst (append_fst hash)
    (fill_law p d hash cyclic x policy i j nonce initial side setup left right) Y

theorem fixed_limit (K : Privacy.Timeout.Kernel) (t : ℕ) (ε : ℝ≥0∞)
    (close : Capped.Fits p d hash cyclic x nonce initial K t ε) :
    tv (record <$> A)
      (Capped.issued p d hash cyclic x policy i j nonce initial K t >>= append hash) ≤ ε :=
  (fixed_distance p d hash cyclic x policy i j nonce initial side setup left right _).trans_le
    (Capped.fixed_bound p d hash cyclic x policy i j nonce initial K t side ε setup left right close)

end Fixed

open Eligibility (AdmittedWhenSignable BothSignable)
variable [DecidableEq Address] (s : Scope) (R : Registration Raw) (i j : Inputs Raw)
    (ok : AdmittedWhenSignable R i j s) (side : Bool)

noncomputable def simulate (K : Privacy.Timeout.Kernel) (t : ℕ) : ProbComp (Output Raw) :=
  Capped.simulate s R i j K t >>= append s.hash

local notation "A" => sampleAudit s R i j side
local notation "O" => sampled s R i j side
include ok

theorem distance (Y : ProbComp (Capped.Shown Raw)) :
    tv (record <$> A) (Y >>= append s.hash) = tv (Capped.embed <$> O) Y :=
  augment_law (append s.hash) Prod.fst (append_fst s.hash) (sample_fill s R i j ok side) Y

theorem simulated_bound (K : Privacy.Timeout.Kernel) (t : ℕ) (ε : ℝ≥0∞)
    (close : ∀ k, BothSignable R i j (R.parameters k) → Privacy.Timeout.CloseAt s R K t ε k) :
    tv (record <$> A) (simulate s R i j K t) ≤ ε :=
  (distance s R i j ok side _).trans_le (ordinary_bound s R i j K t ε side ok close)

omit ok [DecidableEq Address] in
theorem simulator_projection (K : Privacy.Timeout.Kernel) (t : ℕ) :
    Prod.fst <$> simulate s R i j K t =ᵈ Capped.simulate s R i j K t :=
  erase (append s.hash) Prod.fst (append_fst s.hash) _

theorem same_record :
    record <$> sampleAudit s R i j false =ᵈ record <$> sampleAudit s R i j true := by
  refine (sample_fill s R i j ok false).trans ?_
  refine EvalDistEq.trans ?_ (sample_fill s R i j ok true).symm
  exact ((ordinary s R i j ok).map Capped.embed).bind_left (append s.hash)

theorem record_matches {z} (hz : z ∈ support A) :
    ((record z).2 = some (z.2.2,true) ↔ FirstMatch s R i j side z) := by
  simp only [record,Option.some.injEq,Prod.mk.injEq,true_and]
  exact bit s R i j ok side hz

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
