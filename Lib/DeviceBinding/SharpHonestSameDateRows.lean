-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestSameDateShow

/-! Every reached wallet in this two-attempt run has an actual ordered
pair of signing rows. Their DATE values coincide, while each credential
selects its own row by its holder point. The rate below uses the whole
unfiltered experiment, including both refusal and preparation failure. -/

namespace DeviceBinding.SharpDate.Honest.Online.SameDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Privacy.Sampled (Scope)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable (b : Fixture.Basis)
local notation "R" => Privacy.PairTest.registration b
local notation "I" => Privacy.PairTest.first b

def TwoRows (z : Common.View ℕ) : Prop :=
  ∃ k : BLSScalarˣ, z.1.params = (R).parameters k ∧ z.1.issuer = k ∧
    Both b k (z.1.replies,z.1.log)

variable (s : Scope) (hs : ∀ p, s.range p = Fixture.request) [DecidableEq Address] (side : Bool)
local notation "T" => Common.sampled s R I (other b) side

theorem actual_rows {z} (hz : z ∈ support T) (shown : z.2 ≠ none) : TwoRows b z := by
  obtain ⟨k,e,f,params,key,_,eq,stop⟩ := two_attempts b s side hz
  refine ⟨k,params,key,?_⟩
  have yes := mt stop shown
  let p := (R).parameters k
  let l := (R).policy p
  have first : z.1.replies.1 = (issue p k l 1 b.g e).map Entry.reply :=
    congrArg (fun y : Common.Replies × Log ℕ => y.1.1) eq
  have second : z.1.replies.2 = (issue p k l 1 ((2 : BLSScalar) • b.g) f).map Entry.reply :=
    congrArg (fun y : Common.Replies × Log ℕ => y.1.2) eq
  rw [first,second] at yes
  rw [eq,both_iff]
  exact ⟨fun h => yes (.inl (congrArg (Option.map Entry.reply) h)),
    fun h => yes (.inr (congrArg (Option.map Entry.reply) h))⟩

omit [DecidableEq Address] in
theorem reached_some (test : Privacy.Full → Prop) (z : Common.View ℕ)
    (reached : Common.ReachedWith test z) : z.2 ≠ none := by
  have h := reached.2
  intro stop
  rw [stop] at h
  exact h

include hs

theorem release_probability :
    Pr{let z ← T}[TwoRows b z ∧ Common.ReachedWith Common.Passed z] = (1 - fee) ^ 4 := by
  refine Eq.trans ?_ (rates b s hs side).2
  exact prEvent_congr_of_support _ _ _ (fun z hz =>
    ⟨And.right,fun hr => ⟨actual_rows b s side hz (reached_some _ z hr),hr⟩⟩)

theorem witnessed :
    ∃ z ∈ support T, TwoRows b z ∧ Common.ReachedWith Common.Passed z := by
  refine (prEvent_pos_iff T (fun z => TwoRows b z ∧ Common.ReachedWith Common.Passed z)).mp ?_
  rw [release_probability b s hs side]
  exact Common.Test.nonzero

end DeviceBinding.SharpDate.Honest.Online.SameDate
