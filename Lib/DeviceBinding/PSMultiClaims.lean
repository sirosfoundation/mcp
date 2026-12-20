-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiBound
import DeviceBinding.PSMultiResources
import DeviceBinding.PSMultiSeparation
import DeviceBinding.PSMultiLedger
import DeviceBinding.PSMultiAvailability

/-! Interleaved PS attribution for the three tagged slots. The external client sees the same issuer key and has ordinary signing access. The prefix is not rerun during final extraction. -/
namespace DeviceBinding.HonestShows.Multi
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate
open Socket.Credential.MultiUser
open TripleAttribution.ByIssuer
open Pair.Service

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT N : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (p : Parameters)
local notation "P" => DatePm.Ordered.ps p
local notation "R" => (fun pk => contextPs pk ++ scope p)
local notation "U" => TripleAttribution.ByIssuer.pair P R e
local notation "V" => TripleAttribution.ByIssuer.setting P R e
local notation "J" => PSDate.Config.signer (config p) e base
local notation "Rel" => PSDatePm.Config.relation P e

variable [DecidableEq (Address GT)] [SampleableType N] {n : ℕ}
    (A : Adv GT N) (q₂ : ℕ)
variable (a : Schedule GT (DatePm.Ordered.ps p) n A.St)
local notation "K" => PS.publicKey p.bp₂
variable (gen : Function.Surjective fun a : BLSScalar => a • base.val)
local notation "W" => world e base p gen
local notation "G" => (fun k => a.game (K k))
local notation "Q" => Multi.start e base p A a
local notation "attack" => (fun pk => issuerClient e base A q₂ P R (published p) (visibleNym p) pk a)
variable [Fintype N] (encode : N → Octets)
    (inj : Function.Injective encode)
    (hq₂ : ∀ st j, IsQueryBoundP (A.phase2 st j) (· matches .inr _) q₂)
local notation "wins" => Pair.Accepted U (PSDatePm.Config.binds P encode)
local notation "cost" => risk e base p A q₂ a gen

include inj hq₂ in
theorem afterInterleaved :
    ((fun z => (z.1.1,z.1.2.1)) <$> retained e base p A q₂ a =ᵈ original e base p A a) ∧
    (∀ z ∈ support (original e base p A a),
      z.2.2.1 = MultiUser.entitled z.1.2 ∧
      MultiUser.Proven (MultiUser.Tree.reply J z.2.1) z.1.2 ∧
      ∀ m ∈ z.2.2.1, Pair.ReplayRecord.Issued U J z.2.1 m) ∧
    Pr{let z ← retained e base p A q₂ a}[
      wins z.1.2.1 ∧ ¬ Recovered e base p encode z.1.2] ≤ cost ∧
    Pr{let z ← original e base p A a}[
      Fresh encode z.1 z.2 ∧ wins z.2 ∧ ¬ Explains e base p z.2] ≤ cost ∧
    (∀ pk, IsQueryBoundP (attack pk) (fun u => u.isRight = true)
      (a.cap.issues + a.cap.corruptions)) ∧
    exposure e base p A a gen ≤ Ceiling a.cap ∧
    expRuns (retained e base p A q₂ a) ≤ (q₂ : ℝ≥0∞) + 4 ∧
    (∀ (st : A.St) (t : PTable GT), expRuns (Pair.Service.late U A q₂ (st,t)) ≤ (q₂ : ℝ≥0∞) + 4) := by
  have H := miss e base p A q₂ a gen encode inj hq₂
  exact ⟨original_law e base p A q₂ a hq₂,
    fun _ hz => separate e base p A a gen hz,H,
    (unsupported e base p A q₂ a encode hq₂).trans H,
    fun pk => calls e base A q₂ P R (published p) (visibleNym p) pk a,
    ceiling e base p A a gen,executions e base p A q₂ a,
    terminal e p A q₂ (0, fun _ => 0)⟩

end DeviceBinding.HonestShows.Multi
