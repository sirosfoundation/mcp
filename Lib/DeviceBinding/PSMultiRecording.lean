-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiAuditTrail
import DeviceBinding.PSMultiClaims

/-! Specialize the same bound to a service with an internal record of all public requests and answers. The application still receives its original state and the final nonce only. The first field of the old two-phase interface is unused. -/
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

def recorder : Adv GT N where
  St := Recorded GT P n A.St
  phase1 pk := pure (a.first pk,.skip,[])
  phase2 st := A.phase2 st.1

local notation "B" => recorder p A a

omit [SampleableType N] [Fintype N] [AddCommGroup GT] [Module BLSScalar GT] in
theorem final_input (st : Recorded GT P n A.St) (j : N) :
    (B).phase2 st j = A.phase2 st.1 j := rfl

include inj hq₂ in
theorem recorded :
    Pr{let z ← retained e base p B q₂ a.recording}[
      wins z.1.2.1 ∧ ¬ Recovered e base p encode z.1.2] ≤
        risk e base p B q₂ a.recording gen ∧
    Pr{let z ← original e base p B a.recording}[
      Fresh encode z.1 z.2 ∧ wins z.2 ∧ ¬ Explains e base p z.2] ≤
        risk e base p B q₂ a.recording gen := by
  have H := afterInterleaved e base p B q₂ a.recording gen encode inj (fun st j => hq₂ st.1 j)
  exact ⟨H.2.2.1,H.2.2.2.1⟩

end DeviceBinding.HonestShows.Multi
