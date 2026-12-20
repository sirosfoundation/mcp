-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowHistory
import DeviceBinding.PSFamilyRecovery
import Socket.Credential.ServiceAlternatives

/-! # Reuse the certified native family with issuer-indexed contexts

The PS credential check and the two native checks are applied at the
issuer in the actual packet. The selected positions and issuer policy
are the original ones. -/

namespace DeviceBinding.HonestShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open TripleAttribution.ByIssuer
open Pair.Service

variable {GT N : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (p : Parameters)
local notation "P" => DatePm.Ordered.ps p
local notation "R" => (fun pk => contextPs pk ++ scope p)
local notation "U" => TripleAttribution.ByIssuer.pair P R e
local notation "V" => TripleAttribution.ByIssuer.setting P R e
local notation "J" => PSDate.Config.signer (config p) e base
local notation "Rel" => PSDatePm.Config.relation P e

theorem credential : Blocks.PairCore (U) := by
  refine ⟨((P).credentialPart e).domain,?_⟩
  intro k o π
  exact ((install P R o.1.issuer).credentialPart e).core k o π

theorem family : Blocks.MemberChecks (U) := by
  intro i o b
  exact (install P R o.1.issuer).familyPart e i o b

theorem wiring : Blocks.Wiring (U) := by
  exact ⟨((P).wiringPart e).keys,((P).wiringPart e).policy⟩

abbrev Original (N : Type) := Key × List Record × N × HonestShowGate.Decor × (Fin 3 → FieldWord)

/-- Scoring uses only the successful entitled rows. -/
def Explains (z : Original N) : Prop :=
  ∃ u m, Pair.ReplayRecord.Explains (U) J Rel z u m

/-- All three clauses concern the same packet and actual witness map.
They include the native DATE interval, ordered pseudonym, and the
issuer, nonce, signature and disclosed fields. -/
def Recovered (encode : N → Octets) (z : (P).Saved N) : Prop :=
  Pair.ReplayRecord.Recovered (U) J Rel z ∧
  (TripleAttribution.ByIssuer.slot P R e).IssuedBoth z ∧
  (P).Recovered e encode z

theorem explains {encode : N → Octets} {z : (P).Saved N}
    (good : Recovered e base p encode z) : Explains e base p z.1 := by
  obtain ⟨_,u,m,_,_,_,_,ok,_⟩ := good.1
  exact ⟨u,m,ok⟩

theorem decoded (encode : N → Octets) {z : (P).Saved N}
    (acc : (U).Accepted ((P).binds encode) z.1)
    (both : (U).PublicExplanation Rel z ∧ Pair.ReplayRecord.Recovered (U) J Rel z) :
    Recovered e base p encode z := by
  refine ⟨both.2,(TripleAttribution.ByIssuer.slot P R e).issued both.1,?_⟩
  let c := install P R z.1.2.2.2.1.1.issuer
  have ha : (c.pair e).Accepted (c.binds encode) z.1 :=
    ⟨acc.1,acc.2.1,acc.2.2⟩
  exact c.decoded e encode ha both.1

end DeviceBinding.HonestShows
