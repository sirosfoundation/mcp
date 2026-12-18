-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorSimulation

/-! One common capped presentation simulator after two signing calls. Its trial budget comes from the public listing with sound filtering. The real audit records the first-match bit and the actual count on the same release. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Eligibility (AdmittedWhenSignable)
open Privacy Privacy.Supplied Privacy.Timeout Keyed.Live
variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw) (ok : AdmittedWhenSignable R i j s)
    (index : Cover.Metadata) (listing : Listing) (m : ℕ)
    (sound : Cover.Sound index) (listed : Enumerated index listing s R m)
local notation "K" => kernel (replies index listing)
local notation "A" => sampleAudit s R i j
local notation "Z" => simulate s R i j K

theorem only_timeout (t : ℕ) {z} (hz : z ∈ support (Z t)) :
    z.2 = none ↔ ∃ n, z.1.2 = some (n,none) := by
  rw [simulate,mem_support_bind_iff] at hz
  obtain ⟨y,_,hz⟩ := hz
  obtain ⟨eq,h⟩ := append_support s.hash y hz
  rw [eq]
  exact h

include ok sound listed

theorem covered (t : ℕ) (side : Bool) :
    tv (record <$> A side) (Z t) ≤ timeoutFee m t := by
  have ctx := sufficient index listing s R m sound listed
  exact simulated_bound s R i j ok side K t _ (fun k _ => close s R _ m t ctx k)

theorem covered_dyadic (k : ℕ) :
    (record <$> A false =ᵈ record <$> A true) ∧
    ∀ side,
      tv (record <$> A side) (Z ((m + 1)^3 * k)) ≤ ((2 : ℝ≥0∞)^k)⁻¹ ∧
      ∀ z ∈ support (A side),
        ((record z).2 = some (z.2.2,true) ↔ FirstMatch s R i j side z) := by
  refine ⟨same_record s R i j ok,fun side => ?_⟩
  exact ⟨(covered s R i j ok index listing m sound listed _ side).trans (timeout_dyadic m k),
    fun _ hz => record_matches s R i j ok side hz⟩

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
