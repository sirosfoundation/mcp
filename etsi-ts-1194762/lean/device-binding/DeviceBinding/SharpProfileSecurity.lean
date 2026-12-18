-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileView
import DeviceBinding.SharpHonestRawAliasBound

/-! The request and digest are installed once for all public inputs.
The adversarial experiment chooses its own signing and oracle prefix.
The honest experiments separately supply an initial public cache.
Both use the same 32-byte nonce encoding and law. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure Rules where
  range : Parameters → Request
  hash : Digest

def install {Raw St : Type} (r : Rules) (client : Client Raw St)
    (prover : Parameters → St → Replay.Nonce32 → Replay.Prover) :
    Sample.Strategy Raw St Replay.Nonce32 :=
  ⟨client,r.range,r.hash,fun _ => Replay.nonce32,prover⟩

noncomputable def context (r : Rules) (prior : Parameters → Table) : Scope :=
  ⟨r.range,r.hash,fun _ => Replay.nonce32 <$> ($ᵗ Replay.Nonce32),prior⟩

variable {I Raw St : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (client : Client Raw St)
    (prover : Parameters → St → Replay.Nonce32 → Replay.Prover)
    [DecidableEq Address] (q₁ q₂ s : ℕ) (limit : Option ℕ)
local notation "V" => install r client prover
local notation "T" => Sample.Setup.trial draw reg V q₂ limit
local notation "O" => Sample.Setup.reference draw reg V
local notation "U" => Sample.reporterAt V q₂ limit
local notation "B" => Sample.Setup.fee32 q₁ q₂ limit + Sample.Setup.charge draw reg U

/-- All four provider clients are projections of the same public reporter.
Only the claimant of a unique raw input pays the extra alias term. -/
structure Recovery : Prop where
  original : (fun z => (z.1,Sample.forget z.2)) <$> T =ᵈ O
  ledger : ∀ z ∈ support (T), Sample.History z.1 V s z.2
  framed : Pr{let z ← T}[Sample.FrameMiss z.1 V z.2] ≤ B
  unsupported : Pr{let z ← O}[Sample.NoRow z.1 V z.2] ≤ B
  raw : Pr{let z ← T}[Sample.Setup.RawMiss z.1 V z.2] =
    Pr{let z ← T}[Sample.FrameMiss z.1 V z.2] +
      Sample.Setup.aliasMass V draw reg q₂ limit
  runs : Sample.Runs q₂ limit (Prod.snd <$> T)
  calls : ∀ u p, (reg u).Installed p → ∀ {Z : Type} (f : Option Report → Z),
    IsQueryBoundP (Keyed.projectClient U f p) (fun a => a.isRight = true) s

theorem recover (budget : ∀ u, Sample.Budgets (reg u) V q₁ q₂ s) :
    Recovery draw reg r client prover q₁ q₂ s limit := by
  obtain ⟨orig,hist,f,un,cost,calls⟩ :=
    Sample.Setup.recovery draw reg V q₂ limit q₁ s budget
  rw [Sample.Setup.allowance,Sample.Setup.fee32_eq] at f un
  exact ⟨orig,hist,f,un,Sample.Setup.raw_probability V draw reg q₂ limit q₁ s budget,
    cost,calls⟩

end DeviceBinding.SharpDate.Profile
