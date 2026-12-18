-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestSameDateLive
import DeviceBinding.SharpHonestCommonExample

/-! Two genuine signing attempts on the same DATE value. We reuse the
installed two-holder test policy and all original wallet guards. Its
related bases are an algebraic fixture only. -/

namespace DeviceBinding.SharpDate.Honest.Online.SameDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Privacy.Sampled (Inputs Scope good)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable (b : Fixture.Basis)
local notation "R" => Privacy.PairTest.registration b
local notation "I" => Privacy.PairTest.first b

def other : Inputs ℕ := ⟨fun _ => 1,fun _ => (2 : BLSScalar) • b.g,fun _ => 2⟩

theorem holders (p : Parameters) :
    Common.holderAt I p = left b ∧ Common.holderAt (other b) p = right b ∧
    (I).raw p = (other b).raw p ∧ (I).holder p ≠ (other b).holder p ∧
    (I).point p ≠ (other b).point p :=
  ⟨rfl,rfl,rfl,(Privacy.PairTest.distinct b p).2⟩

variable (s : Scope) (hs : ∀ p, s.range p = Fixture.request)
include hs

theorem admitted (p : Parameters) (hp : (R).Installed p) :
    good s R I p ∧ good s R (other b) p := by
  obtain ⟨k,_,rfl⟩ := ((R).installed_iff p).mp hp
  let p := (R).parameters k
  refine ⟨⟨1,?_⟩,⟨1,?_⟩⟩
  · change Admissible p (s.range p) ((R).policy p) 1 b.g 1 1
    rw [hs]
    exact (admissible b k).1
  · change Admissible p (s.range p) ((R).policy p) 1 ((2 : BLSScalar) • b.g) 2 1
    rw [hs]
    exact (admissible b k).2

variable [DecidableEq Address] (side : Bool)
local notation "T" => Common.sampled s R I (other b) side

omit hs in
theorem two_attempts {z} (hz : z ∈ support T) :
    ∃ (k : BLSScalarˣ) (e f : BLSScalar),
      z.1.params = (R).parameters k ∧ z.1.issuer = k ∧
      z.1.calls = [((b.g,1),e),(((2 : BLSScalar) • b.g,1),f)] ∧
      (z.1.replies,z.1.log) = result b k e f ∧
      (z.1.replies.1 = none ∨ z.1.replies.2 = none → z.2 = none) := by
  rw [Common.sampled_law,mem_support_bind_iff] at hz
  obtain ⟨k,_,hk⟩ := hz
  let p := (R).parameters k
  have cyc : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1) := (R).cyclic
  change z ∈ support (Common.real p (s.range p) s.hash cyc k ((R).policy p)
    (left b) (right b) (s.nonce p) (s.prior p) side) at hk
  rw [Common.real_law,mem_support_bind_iff] at hk
  obtain ⟨e,_,he⟩ := hk
  rw [mem_support_bind_iff] at he
  obtain ⟨f,_,hf⟩ := he
  rw [Common.onCoins,support_map] at hf
  obtain ⟨y,hy,rfl⟩ := hf
  let answers := Common.receipts p k ((R).policy p) (left b) (right b) e f
  refine ⟨k,e,f,rfl,rfl,rfl,rfl,?_⟩
  change y ∈ support (Common.proceed p (s.range p) s.hash cyc ((R).policy p)
    (left b) (right b) (s.nonce p) (s.prior p) side answers) at hy
  change answers.1 = none ∨ answers.2 = none →
    Common.decisionView p (s.range p) s.hash k y = none
  rcases miss : answers with ⟨a,c⟩
  rw [miss] at hy
  cases a <;> cases c <;> simp [Common.proceed] at hy ⊢
  all_goals rw [hy]; rfl

theorem rates :
    Pr{let z ← T}[Common.ReachedWith (fun _ => True) z] = (1 - fee) ^ 2 ∧
    Pr{let z ← T}[Common.ReachedWith Common.Passed z] = (1 - fee) ^ 4 :=
  Common.sampled_rates side s R I (other b) (admitted b s hs)

end DeviceBinding.SharpDate.Honest.Online.SameDate
