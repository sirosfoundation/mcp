-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiPort

/-! The issuer client uses the public deployment and keys. No held signature, issuer secret or private log is an input. -/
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

variable (C : Installed) (ctx : VectorKey → Octets)
    (pub : Public) (name : Record → BlsG1) (pk : VectorKey)

def grant (_ : Record) : ProbComp Bool := pure true

noncomputable def simulate (m : Record) (q : Nonce × PTable GT) :=
  HonestShowGate.auxiliary e base pub (m 0) (name m) pk q.1 q.2

noncomputable def finish (z : (port GT C).End A.St) : ProbComp Candidate :=
  Prod.fst <$> Pair.Service.late (TripleAttribution.ByIssuer.pair C ctx e) A q₂ (z.1,z.2.1)

variable (a : Schedule GT C n A.St)

noncomputable def issuerClient :=
  MultiUser.Tree.client (R₁ := BlsG1) (R₂ := BlsG1) grant (simulate e base pub name pk)
    (finish e A q₂ C ctx) (a.script pk)

theorem calls :
    IsQueryBoundP (issuerClient e base A q₂ C ctx pub name pk a) (fun u => u.isRight = true)
      (a.cap.issues + a.cap.corruptions) :=
  MultiUser.Tree.calls grant (simulate e base pub name pk) (finish e A q₂ C ctx)
    (a.script pk) _ _ (Port.checked (a.steps pk)
      (Port.start (port GT C) n (a.first pk) (fun _ => none) a.cap)).2

end DeviceBinding.HonestShows.Multi
