-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiProject
import DeviceBinding.PSMultiPublic
import DeviceBinding.PSMultiLive

/-! Define the real retained issuer score directly through the adversary state and actual shared table. No observer gets the journal. -/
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

def attachKey (k : Key) (x : Candidate × List Record) := (k,x.1,x.2)

noncomputable def finalPair (z : (port GT P).End A.St) (l : List Record) :=
  (fun x => (x,l)) <$> finish e A q₂ P R z

noncomputable def score (k : Key) : ProbComp (Candidate × List Record) :=
  execute e base p A a k >>= fun z => finalPair e p A q₂ z.1 (MultiUser.entitled z.2)

noncomputable def scored : ProbComp (Key × Candidate × List Record) := do
  let k ← (J).keyGen
  attachKey k <$> score e base p A q₂ a k

theorem projection :
    (fun z => (z.1.1,(U).authOut z.1.2.2.2,z.1.2.1)) <$>
      Pair.Service.outputs U A Q q₂ = scored e base p A q₂ a := by
  exact MultiUser.project U A q₂ (J).keyGen (execute e base p A a)
    (fun z => (z.1.2.2,z.2)) (fun z => (z.1.1,z.1.2.1)) (fun z => MultiUser.entitled z.2)

end DeviceBinding.HonestShows.Multi
