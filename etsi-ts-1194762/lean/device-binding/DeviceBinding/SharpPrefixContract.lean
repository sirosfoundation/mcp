-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrefixMatch
import DeviceBinding.SharpPrefixSimulation
import DeviceBinding.SharpPrivacyReadCommon

/-! One presentation after a finite list of public reads. The lookup
bound q, distinct cell bound m and post-nonce budget q₂ are separate.
The second privacy experiment really makes both signing requests. -/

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
local notation "Left" => AfterKey.realView draw reg (read path) r i
local notation "Right" => AfterKey.realView draw reg (read path) r j
local notation "K" => (fun _ : ByteArray => (none : Option (Request × PluginNonce)))
local notation "Both" => AfterKey.both draw reg (read path) r i j

structure Contract : Prop where
  guarantees : AfterKey.Guarantees draw reg (read path) r i j m C prover q q₂ 1 limit
  signing_prefix : project <$> Runs =ᵈ enroll draw reg i path
  prefix_calls : ∀ p, IsQueryBoundP (C p) (fun _ => True) (q+1)
  simulated : ∀ k : ℕ,
    let t := (m+1)^3*k
    let sim := simulate draw reg r path K t
    tv (Privacy.ReadList.embed <$> Left) sim ≤ ((2 : ℝ≥0∞)^k)⁻¹ ∧
    tv (Privacy.ReadList.embed <$> Right) sim ≤ ((2 : ℝ≥0∞)^k)⁻¹
  issued : ∀ k side, tv (Privacy.ReadList.keepBoth <$> Both side)
      (Privacy.ReadList.common draw reg r i j K path ((m+1)^3*k)) ≤ ((2 : ℝ≥0∞)^k)⁻¹

theorem contract (bound : ∀ p, (path p).length ≤ q)
    (size : ∀ p, (path p).toFinset.card ≤ m)
    (phase : ∀ u p, (reg u).Installed p → ∀ st n,
      IsQueryBoundP (prover p st n) (fun a => a.isRight = true) q₂)
    (ok : admitted reg (Prefix.scope r (fun _ => none)) i)
    (other : admitted reg (Prefix.scope r (fun _ => none)) j) :
    Contract draw reg r i j path prover q m q₂ limit := by
  obtain ⟨suite,samePrefix,total⟩ :=
    application draw reg r i j path prover q m q₂ bound phase size ok other limit
  exact ⟨suite,samePrefix,total,
    fun k => ⟨bounded draw reg r i path q m bound size ok k,
      bounded draw reg r j path q m bound size other k⟩,
    fun k => (Privacy.ReadList.common_dyadic draw reg r i j K path m
      Cover.unclassified size ok other k).2⟩

end Lookups

end DeviceBinding.SharpDate.Profile
