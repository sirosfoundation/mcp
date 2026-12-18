-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorSimulation
import DeviceBinding.SharpPriorSuppress
import DeviceBinding.SharpPriorOnTouch

/-! Exact error of the public suppressing simulator after two signing calls. The real event is measured on the ordinary issuer view and also on the corresponding live audit. A suppressed release is a wallet stop in the simulated view, with no simulator timeout. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Eligibility (AdmittedWhenSignable)
variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw) (ok : AdmittedWhenSignable R i j s) (side : Bool)

noncomputable def suppressReport : ProbComp (Output Raw) :=
  (Capped.embed <$> suppressSample s R i j) >>= append s.hash

local notation "A" => sampleAudit s R i j side
local notation "O" => sampled s R i j side
local notation "Z" => suppressReport s R i j

include ok

theorem suppress_exact :
    tv (record <$> A) Z = Pr{let z ← O}[Touched s.hash z] := by
  rw [suppressReport,distance s R i j ok side,embed_tv]
  exact (suppress_charge s R i j ok side).exact_tv

theorem suppress_first :
    tv (record <$> A) Z =
      Pr{let z ← A}[Touched s.hash z.1 ∧ ReachedWith Passed z.1 ∧ ¬ Complete z] :=
  (suppress_exact s R i j ok side).trans (contact_projection s R i j ok side).symm

theorem suppress_recovery :
    Pr{let z ← A}[FirstMatch s R i j side z] =
      (Eligibility.mass R i j * (1 - fee) ^ 4 - tv (record <$> A) Z) *
        Replay.HonestRun.hitRate := by
  rw [suppress_exact s R i j ok side,touched_rate s R i j ok side]

omit ok in
theorem suppress_no_timeout {z} (hz : z ∈ support Z) :
    z.2 ≠ none := by
  rw [suppressReport,mem_support_bind_iff] at hz
  obtain ⟨y,hy,hz⟩ := hz
  rw [support_map] at hy
  obtain ⟨v,_,rfl⟩ := hy
  intro err
  obtain ⟨n,hn⟩ := (append_support s.hash _ hz).2.mp err
  cases h : v.2 <;> simp [Capped.embed,h] at hn

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
