-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiOriginal

/-! Every attempted prior display, including a refusal, contributes a nonce. A copy of the packet with altered answer decorations is still a copy. -/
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
local notation "Q" => Multi.start e base p A a

def Fresh {C : Installed} (encode : N → Octets) (h : History GT C n) (z : Original N) : Prop :=
  ∀ row ∈ h.1, encode z.2.2.1 ≠ (DateComparison.Six.pluginNonce row.1).val ∧
    ∀ y, row.2.2 = some y → ∀ o, y.1.1.1 = some o → z.2.2.2.1.1 ≠ o.1

variable (encode : N → Octets)
local notation "wins" => Pair.Accepted U (PSDatePm.Config.binds P encode)

theorem unsupported
    (hq₂ : ∀ st j, IsQueryBoundP (A.phase2 st j) (· matches .inr _) q₂) :
    Pr{let z ← original e base p A a}[
      Fresh encode z.1 z.2 ∧ wins z.2 ∧ ¬ Explains e base p z.2] ≤
    Pr{let z ← retained e base p A q₂ a}[
      wins z.1.2.1 ∧ ¬ Recovered e base p encode z.1.2] := by
  rw [← (original_law e base p A q₂ a hq₂).prEvent_eq,prEvent_map]
  refine prEvent_mono _ _ _ ?_
  rintro z ⟨_,ok,no⟩
  exact ⟨ok,fun good => no (explains e base p good)⟩

end DeviceBinding.HonestShows.Multi
