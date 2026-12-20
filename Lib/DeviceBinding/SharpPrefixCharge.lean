-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCacheRecovery
import DeviceBinding.SharpHonestListPrice
import DeviceBinding.SharpPrefixContract

/-! The nonce coefficient in the recovery bound can be smaller than
the number of prior queries. It does not reduce the call budget.
The original event includes failed signing requests and every nonce. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace Lookups

variable [DecidableEq Address]

variable {Raw I : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw) (path : ListAt)
local notation "Init" => Prefix.scope r (fun _ => none)
local notation "Real" => AfterKey.realView draw reg (read path) r i
local notation "Sim" => AfterKey.publicView draw reg (read path) r
local notation "Runs" => AfterKey.runs draw reg (read path) r i
local notation "Prep" => prepare path

variable (prover : Parameters → State → Replay.Nonce32 → Replay.Prover)
    (q m q₂ : ℕ) (limit : Option ℕ)
local notation "C" => client path i
local notation "V" => install r C prover
local notation "E" => Sample.Recorded.trials draw reg V q₂ limit
local notation "G" => Sample.Recorded.reference draw reg V
local notation "T" => Sample.Setup.trial draw reg V q₂ limit
local notation "O" => Sample.Setup.reference draw reg V
local notation "Charge" => Sample.Setup.charge draw reg (Sample.reporterAt V q₂ limit)
local notation "D" => Sample.Recorded.hits draw reg V

structure Scored (b : ℕ) : Prop where
  actual : (fun z => (z.1,z.2.1,Sample.forget z.2.2)) <$> E =ᵈ G
  plain : (fun z => (z.1,z.2.2)) <$> G =ᵈ O
  lifted : (fun z => (z.1,z.2.2)) <$> E =ᵈ T
  common : project <$> Runs =ᵈ
      (fun z => (z.1,z.2.2.1,z.2.1.1,z.2.1.2,z.2.2.2.1)) <$> G
  contact : D ≤ (b : ℝ≥0∞) / 2^256
  missed : Pr{let z ← T}[Sample.FrameMiss z.1 V z.2] ≤
    D + Sample.Recorded.penalty q₂ limit + Charge
  unbacked : Pr{let z ← O}[Sample.NoRow z.1 V z.2] ≤
    D + Sample.Recorded.penalty q₂ limit + Charge
  framed : Pr{let z ← T}[Sample.FrameMiss z.1 V z.2] ≤ Sample.Setup.fee32 b q₂ limit + Charge
  unsupported : Pr{let z ← O}[Sample.NoRow z.1 V z.2] ≤ Sample.Setup.fee32 b q₂ limit + Charge

variable (bound : ∀ p, (path p).length ≤ q)
    (phase : ∀ u p, (reg u).Installed p → ∀ st n,
      IsQueryBoundP (prover p st n) (fun a => a.isRight = true) q₂)
    (ok : admitted reg (Prefix.scope r (fun _ => none)) i)
include bound phase ok

theorem scored (b : ℕ) (sm : ∀ u, Sample.Recorded.Price (reg u) V b) :
    Scored draw reg r i path prover q₂ limit b := by
  obtain ⟨joint,trial,plain,_,miss,bad,_⟩ :=
    Sample.Recorded.recovery draw reg V q₂ limit q 1 (budgets reg r i path prover q q₂ bound phase)
  have reduced := Sample.Recorded.allowance_le draw reg V q₂ limit b sm
  rw [Sample.Setup.allowance,Sample.Setup.fee32_eq] at reduced
  have limitD := Sample.Recorded.count draw reg V b sm
  simp only [Replay.Nonce32,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at limitD
  exact ⟨joint,plain,trial,(prefix_law draw reg r i path ok).trans
    (Sample.Recorded.enrollment draw reg V).symm,limitD,
    miss,bad,miss.trans reduced,bad.trans reduced⟩

theorem by_cells (size : ∀ p, (path p).toFinset.card ≤ m) :
    Scored draw reg r i path prover q₂ limit m :=
  scored draw reg r i path prover q q₂ limit bound phase ok m
    (fun u => cells (reg u) r i path prover m size)

theorem by_nonces (b : ℕ) (cover : ∀ p, ∃ ns : Finset Replay.Nonce32, ns.card ≤ b ∧
    ∀ n o j, Replay.key p (r.range p) (Replay.nonce32 n) r.hash o j ∈ path p → n ∈ ns) :
    Scored draw reg r i path prover q₂ limit b :=
  scored draw reg r i path prover q q₂ limit bound phase ok b
    (fun u => nonces (reg u) r i path prover b cover)

end Lookups

end DeviceBinding.SharpDate.Profile
