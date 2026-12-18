-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileAfterIssuer

/-! One presentation under an installed issuer and actual public
lookup history. Recovery is for a budgeted client. The honest program
uses one signing attempt and stops replay after four complete runs. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace AfterKey

variable {Raw I H T : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (read : Parameters → ProbComp (H × Table)) (coins : ProbComp T)
    (prepare : T → Parameters → H × Table)

    (r : Rules) (i j : Inputs Raw) [DecidableEq Address]
local notation "S" => scope r prepare
local notation "U" => Prefix.scope r
local notation "W" => runs draw reg read r i
local notation "Real" => realView draw reg read r i
local notation "Sim" => publicView draw reg read r
local notation "D" => tv Real Sim
local notation "Hot" => Prefix.contact r i
local notation "Y" => Prefix.accepts r i
local notation "G" => Prefix.returns r i
local notation "A" => (1 - Honest.fee)^3
local notation "E" => Replay.HonestRun.hitRate
variable (m : ℕ)

structure ShowLaw : Prop where
  acceptance : Pr{let z ← W}[Y z] = A
  simulation : D = Pr{let z ← W}[Hot z]
  upper : D ≤ NonceContact.fee32 m
  delivery : Pr{let z ← W}[Y z ∧ G z] = (A - D) * E
  ledger : ∀ z ∈ support W, attributed (U z.1.2) i z.2
  framed_return : Pr{let z ← W}[Y z ∧ framed (U z.1.2) i z.2] = (A - D) * E
  framed_miss : Pr{let z ← W}[Y z ∧ ¬ framed (U z.1.2) i z.2] = A - (A - D) * E
  clean : Pr{let z ← W}[lacksRow (U z.1.2) i z.2 ∨ reportsWin (U z.1.2) i z.2] = 0
  calls : ∀ u cache p, IsQueryBoundP ((reg u).cappedHolder (plan (U cache) i) p)
    (fun a => a.isRight = true) 1
  runs_le : ∀ z ∈ support W, counter z.2.2.2 ≤ 4

variable (law : ∀ p, read p =ᵈ (fun t => prepare t p) <$> coins)
    (size : ∀ t ∈ support coins, ∀ u p, (reg u).Installed p → CacheSize (prepare t p).2 m)
    (ok : admitted reg (Prefix.scope r (fun _ => none)) i)
    (other : admitted reg (Prefix.scope r (fun _ => none)) j)
include law size ok

theorem one_show : ShowLaw draw reg read r i m := by
  have sup := fun z hz => supported draw reg read coins prepare r i law ok (z := z) hz
  have acc := accept_mass draw reg read coins prepare r i law ok
  have got := return_mass draw reg read coins prepare r i law ok
  have facts (z) (hz : z ∈ support W) :=
    honest_score (U z.1.2) i (sup z hz).2.1
  have result := (prEvent_congr_of_support W (fun z => Y z ∧ framed (U z.1.2) i z.2)
    (fun z => Y z ∧ G z) (fun z hz => and_congr_right (fun _ => (facts z hz).2.2))).trans got
  refine ⟨acc,exact_loss draw reg read coins prepare r i law ok,
    cache draw reg read coins prepare r i law ok size,got,fun z hz => (sup z hz).2.1,
    result,?_,?_,fun u prior => (reg u).capped_calls (plan (U prior) i),
    fun z hz => (sup z hz).1⟩
  · have eq := prEvent_eq_prEvent_and_add_prEvent_and_not W Y (fun z => framed (U z.1.2) i z.2)
    rw [← result,← acc,eq,ENNReal.add_sub_cancel_left (prEvent_ne_top _)]
  · rw [prEvent_eq_zero_iff]
    intro z hz
    obtain ⟨row,none,_⟩ := facts z hz
    exact fun bad => bad.elim row none

variable {St : Type} (client : Client Raw St)
    (prover : Parameters → St → Replay.Nonce32 → Replay.Prover)
    (q₁ q₂ s : ℕ) (limit : Option ℕ)

structure Guarantees : Prop where
  recovery : Recovery draw reg r client prover q₁ q₂ s limit
  left : ShowLaw draw reg read r i m
  right : ShowLaw draw reg read r j m
  privacy : Real =ᵈ realView draw reg read r j
  issuer : both draw reg read r i j false =ᵈ both draw reg read r i j true

include other
theorem combine (budget : ∀ u, Sample.Budgets (reg u) (install r client prover) q₁ q₂ s) :
    Guarantees draw reg read r i j m client prover q₁ q₂ s limit :=
  ⟨recover draw reg r client prover q₁ q₂ s limit budget,
    one_show draw reg read coins prepare r i m law size ok,
    one_show draw reg read coins prepare r j m law size other,
    same draw reg read coins prepare r i j law ok other,
    issuer_equal draw reg read r i j ok other⟩

end AfterKey

end DeviceBinding.SharpDate.Profile
