-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestTape
import DeviceBinding.SharpHonestFixture

/-! Four requests against the existing related-generator fixture. A
denominator refusal and a policy refusal intervene between two successful
calls on the same input. A supported signing tape yields the stated replies
and log in the actual online challenge. No random exponent is fixed in the
definition of that challenge. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable (b : Fixture.Basis)
local notation "P" => Fixture.sharp b
local notation "D" => Fixture.request

def sendOne (pk : BlsG1) (m : ℕ) : OracleComp (SignerSpec ℕ) (Option Signature) :=
  liftM ((SignerSpec ℕ).query (.inr (pk,m)))

def probe (pk : BlsG1) (_ : Parameters) :
    OracleComp (SignerSpec ℕ) (List (Option Signature)) := do
  let a ← sendOne pk 1
  let b ← sendOne pk 1
  let c ← sendOne pk 4
  let d ← sendOne pk 1
  pure [a,b,c,d]

theorem probe_bound (pk : BlsG1) (p : Parameters) :
    IsQueryBoundP (probe pk p) (fun t => t.isRight = true) 4 := by
  simp [probe,sendOne,isQueryBoundP_query_bind_iff]

def ledger : Ledger ℕ :=
  [((b.g,1),1),((b.g,1),-1),((b.g,4),1),((b.g,1),2)]

theorem probe_run :
    (simulateQ (preloaded P 1 fixturePolicy) (probe b.g P)).run ([1,-1,1,2],[]) =
      pure ((ledger b).map (reply P 1 fixturePolicy),[],ledger b) := by
  simp only [probe,sendOne,simulateQ_bind,simulateQ_spec_query,preloaded,StateT.run,
    takeStep,simulateQ_pure]
  rfl

theorem two_successes :
    ∃ a c, a.input = (b.g,1) ∧ c.input = a.input ∧
      a.reply.2 = 1 ∧ c.reply.2 = 2 ∧
      successful P 1 fixturePolicy (ledger b) = [a,c] ∧
      (ledger b).map (reply P 1 fixturePolicy) =
        [some a.reply,none,none,some c.reply] := by
  obtain ⟨⟨a,ha,_⟩,bad,denied⟩ := fixture_calls b
  have req := request_eq P D 1 fixturePolicy 1 b.g 1 1 (fixture_setup b) (fixture_admissible b)
  have gen : issue P 1 fixturePolicy 1 b.g 2 ≠ none := by
    have s : sign P 1 (b.g,1) 2 ≠ none := by
      rw [ne_eq,refused]
      exact not_or.mpr ⟨by decide,(fixture_admissible b).numerator⟩
    obtain ⟨σ,hs⟩ := Option.ne_none_iff_exists'.mp s
    simp [issue,req,hs]
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp gen
  have ia := (ready_of_issue P D 1 fixturePolicy 1 b.g 1 1
    (fixture_setup b) (fixture_admissible b) 1 ha).1
  have ic := (ready_of_issue P D 1 fixturePolicy 1 b.g 1 1
    (fixture_setup b) (fixture_admissible b) 2 hc).1
  refine ⟨a,c,ia,ic.trans ia.symm,(exact_entry _ _ _ _ _ _ ha).1,
    (exact_entry _ _ _ _ _ _ hc).1,?_⟩
  simp [successful,reply,ledger,entry,ha,bad,denied,hc]

theorem probe_supported :
    ((ledger b).map (reply P 1 fixturePolicy),successful P 1 fixturePolicy (ledger b)) ∈
      support (challenge P 1 fixturePolicy (probe b.g)) := by
  let out := ((ledger b).map (reply P 1 fixturePolicy),successful P 1 fixturePolicy (ledger b))
  have supported : [1,-1,1,2] ∈ support (tickets 4) := by
    simp [tickets,support_uniformSample]
  have yes : out ∈ support (bounded P 1 fixturePolicy 4 (probe b.g)) := by
    rw [bounded,mem_support_bind_iff]
    refine ⟨_,supported,?_⟩
    rw [probe_run,map_pure,support_pure]
    exact Set.mem_singleton _
  have law := bounded_law P 1 fixturePolicy 4 (probe b.g) (probe_bound _ _)
  have pos := (prEvent_pos_iff _ (fun z => z = out)).mpr ⟨out,yes,rfl⟩
  rw [law.prEvent_eq] at pos
  obtain ⟨_,hz,rfl⟩ := (prEvent_pos_iff _ _).mp pos
  exact hz

end DeviceBinding.SharpDate.Honest.Online
