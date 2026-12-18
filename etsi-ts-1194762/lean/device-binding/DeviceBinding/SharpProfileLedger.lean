-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveLedger
import DeviceBinding.SharpProfilePrefixContract

/-! A live, randomized wallet links the two issuance events without
using any of the four adversarial provider assumptions. A missed frame
is counted on accepted packets only. The same row still supports them. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw I : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (s : Scope) (i : Inputs Raw)
local notation "P" => plan s i

def attributed (z : Trace Raw) : Prop := LedgerFacts z.1 P z.2
def framed (z : Trace Raw) : Prop := FrameRun z.1 P z.2

def lacksRow (z : Trace Raw) : Prop :=
  let p := z.1.parameters z.2.1
  ¬ Backed p ((P).range p) z.2.1 (z.1.policy p) (attachReplay z.2.2)

def reportsWin (z : Trace Raw) : Prop :=
  let p := z.1.parameters z.2.1
  let a := attachReplay z.2.2
  Wins p z.2.1 a.1.log (answerOf p ((P).range p) (P).hash a.1.nonce a.2.1)

theorem honest_score {z : Trace Raw} (facts : attributed s i z) :
    ¬ lacksRow s i z ∧ ¬ reportsWin s i z ∧
    (framed s i z ↔ delivered s i z) :=
  ⟨fun no => no facts.row,facts.honest,facts.reader⟩

variable [DecidableEq Address] (ok : admitted reg s i)
local notation "T" => live draw reg s i

include ok in
theorem ledger {z} (hz : z ∈ support T) : attributed s i z := by
  rw [live,Sample.Setup.joint,mem_support_bind_iff] at hz
  obtain ⟨u,_,h⟩ := hz
  rw [support_map] at h
  obtain ⟨y,hy,rfl⟩ := h
  exact ledger_live (reg u) P (ok u) hy

/-- This partition is over the actual release and successful row, with the
original signing coin and verifier cache still coupled to the reader. -/
structure Accounting (X : ProbComp (Trace Raw)) (price : ℝ≥0∞) : Prop where
  records : ∀ z ∈ support X, attributed s i z
  no_exception : Pr{let z ← X}[lacksRow s i z ∨ reportsWin s i z] = 0
  success : Pr{let z ← X}[accepted s i z ∧ framed s i z] = price
  missed : Pr{let z ← X}[accepted s i z ∧ ¬ framed s i z] = (1 - Honest.fee)^3 - price

omit [DecidableEq Address] in
theorem accounting (X : ProbComp (Trace Raw)) (price : ℝ≥0∞)
    (facts : ∀ z ∈ support X, attributed s i z)
    (acc : Pr{let z ← X}[accepted s i z] = (1 - Honest.fee)^3)
    (returned : Pr{let z ← X}[accepted s i z ∧ delivered s i z] = price) :
    Accounting s i X price := by
  have success := (prEvent_congr_of_support X
    (fun z => accepted s i z ∧ framed s i z)
    (fun z => accepted s i z ∧ delivered s i z)
    (fun z hz => and_congr_right (fun _ => (honest_score s i (facts z hz)).2.2))).trans returned
  refine ⟨facts,?_,success,?_⟩
  · rw [prEvent_eq_zero_iff]
    intro z hz
    obtain ⟨row,none,_⟩ := honest_score s i (facts z hz)
    exact fun bad => bad.elim row none
  · have eq := prEvent_eq_prEvent_and_add_prEvent_and_not X (accepted s i) (framed s i)
    rw [← acc,← success,eq,ENNReal.add_sub_cancel_left (prEvent_ne_top _)]

include ok in
theorem live_accounting : Accounting s i T
    (((1 - Honest.fee)^3 - tv (viewLaw draw reg s i) (simulator draw reg s)) *
      Replay.HonestRun.hitRate) := by
  obtain ⟨acc,_,mass,_⟩ := Profile.one_show draw reg s i ok
  exact accounting s i T _ (fun _ => ledger draw reg s i ok) acc mass

end DeviceBinding.SharpDate.Profile
