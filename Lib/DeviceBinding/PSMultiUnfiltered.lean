-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiClaims
import DeviceBinding.PSMultiProofRows
import DeviceBinding.PSMultiDelay

/-! Even before any anti-copy or nonce test, acceptance without an entitled record is covered. This is a joint probability over all attempts, not a conditional probability. -/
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
theorem unsupported_all :
    Pr{let z ← original e base p A a}[
      wins z.2 ∧ ¬ Explains e base p z.2] ≤ cost := by
  have H := afterInterleaved e base p A q₂ a gen encode inj hq₂
  rw [← H.1.prEvent_eq,prEvent_map]
  refine le_trans (prEvent_mono _ _ _ ?_) H.2.2.1
  rintro z ⟨ok,no⟩
  exact ⟨ok,fun good => no (explains e base p good)⟩

end DeviceBinding.HonestShows.Multi
