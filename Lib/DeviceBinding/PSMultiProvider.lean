-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiCompare

/-! One ordinary PS signature advantage for the exact public reporter. -/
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

noncomputable def signatureCost := Pair.onlineForge J attack

theorem provider :
    Pr{let z ← scored e base p A q₂ a}[
        Pair.IsForgery (PS.scheme e (P).base 6) z.1 z.2.1 z.2.2] ≤
      signatureCost e base p A q₂ a + exposure e base p A a gen := by
  let : MeasurableSpace (Key × Candidate × List Record) := ⊤
  exact (prEvent_le_prEvent_add_measureETVDist (scored e base p A q₂ a)
    (Pair.onlineTrial J attack) (fun z => Pair.IsForgery (PS.scheme e (P).base 6) z.1 z.2.1 z.2.2)
    Measurable.of_discrete).trans (add_le_add le_rfl (compare e base p A q₂ a gen))

end DeviceBinding.HonestShows.Multi
