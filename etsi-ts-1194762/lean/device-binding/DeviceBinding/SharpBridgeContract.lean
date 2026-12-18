-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeRow
import DeviceBinding.SharpBridgePrivacy

/-! The same randomized public-input signing client and holder supply
the scored original, the honest wallet and the verifier-view projection.
D prices exactly the suppressed releases, before any choice of transcript.
The two replay continuations have separate statements and run counts. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt)

variable [DecidableEq Address]
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Read" => Profile.Lookups.read path
local notation "Runs" => Profile.AfterKey.runs Draw Regs Read r i
local notation "Exp" => Sample.Recorded.reference Draw Regs V
local notation "Init" => Profile.Prefix.scope r (fun _ => none)

local notation "Hit" => Sample.Recorded.hits Draw Regs V
variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)

variable (q m : ℕ) (limit : Option ℕ)
local notation "P" => prover R r i dummy
local notation "O" => Sample.Setup.reference Draw Regs V
local notation "F" => Sample.Setup.trial Draw Regs V 3 limit
local notation "D" => tv (view R r i dummy path) (Profile.AfterKey.publicView Draw Regs Read r)
local notation "A" => (1 - Honest.fee)^3
local notation "K" => Sample.Recorded.penalty 3 limit
local notation "Fees" => Sample.Setup.charge Draw Regs (Sample.reporterAt V 3 limit)

structure Installed : Prop where
  projected : strip <$> Runs =ᵈ inspect r <$> Exp
  accept : Pr{let z ← Exp}[
      let k := z.2.2.1
      let p := z.1.parameters k
      Replay.Accepted p (r.range p) (Replay.nonce32 z.2.2.2.2.1) r.hash k z.2.2.2.2.2] = A
  supported : Pr{let z ← O}[Sample.NoRow z.1 V z.2] = 0
  contact : Hit = Pr{let z ← Runs}[Profile.Prefix.contact r i z]
  distance : Hit = D
  prior : D ≤ NonceContact.fee32 m
  missed : Pr{let z ← F}[Sample.FrameMiss z.1 V z.2] ≤ D + K + Fees
  security : Profile.Lookups.Scored Draw Regs r i path P 3 limit m
  all : Profile.Lookups.Contract Draw Regs r i i path P q m 3 limit

variable (bound : ∀ p, (path p).length ≤ q) (size : ∀ p, (path p).toFinset.card ≤ m)

include bound ok in
theorem hit_distance : Hit = D :=
  (hit_mass R r i dummy path ok).trans (view_loss R r i dummy path q bound ok).symm

include bound size ok in
theorem installed : Installed R r i dummy path q m limit := by
  have act := Profile.Lookups.contract Draw Regs r i i path P q m 3 limit bound size
    (fun _ p _ => calls p R r i dummy) ok ok
  have score := Profile.Lookups.by_cells Draw Regs r i path P q m 3 limit bound
    (fun _ p _ => calls p R r i dummy) ok size
  have hd := hit_distance R r i dummy path ok q bound
  have hh := honest_contact R r i dummy path ok
  have showLaw := act.guarantees.left
  exact ⟨one_original R r i dummy path ok,
    (honest_acceptance R r i dummy path ok).trans showLaw.acceptance,
    no_row_zero R r i dummy path ok,hh,hd,
    (hd.symm.trans (hh.trans showLaw.simulation.symm)).trans_le showLaw.upper,
    by rw [← hd]; exact score.missed,score,act⟩

end DeviceBinding.SharpDate.Bridge
