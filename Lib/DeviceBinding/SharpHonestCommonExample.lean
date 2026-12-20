-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCommonRelease
import DeviceBinding.SharpPrivacyFixture

/-! A nontrivial application to the existing two-holder fixture.
Use its explicitly extended admission policy and related generators.
Both successful rows are visible, with different raw records, encoded
values and holder points. No security property of these generators is
assumed or concluded. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

open OracleComp OracleSpec

open ENNReal
open Privacy.Sampled (Scope good)

namespace Test

variable (b : Fixture.Basis) (hash : Digest)
    (nonce : Parameters → ProbComp PluginNonce) (prior : Parameters → Table)

def scope : Scope := ⟨fun _ => Fixture.request,hash,nonce,prior⟩

local notation "R" => Privacy.PairTest.registration b
local notation "I" => Privacy.PairTest.first b
local notation "J" => Privacy.PairTest.second b
local notation "S" => scope hash nonce prior

theorem admitted (p : Parameters) (hp : (R).Installed p) :
    good S R I p ∧ good S R J p := by
  obtain ⟨left,right⟩ := Privacy.PairTest.both b p hp
  exact ⟨⟨1,left⟩,⟨2,right⟩⟩

def TwoRows (z : View ℕ) : Prop :=
  ∃ a c : Entry ℕ, z.1.log = [a,c] ∧ z.1.replies = (some a.reply,some c.reply) ∧
    z.1.calls = [((b.g,1),a.reply.2),(((2 : BLSScalar) • b.g,2),c.reply.2)] ∧
    a.raw = 1 ∧ c.raw = 2 ∧ a.input = (b.g,1) ∧ c.input = ((2 : BLSScalar) • b.g,2) ∧
    a.raw ≠ c.raw ∧ a.input.1 ≠ c.input.1 ∧ a.input.2 ≠ c.input.2

variable [DecidableEq Address] (side : Bool)

local notation "T" => sampled S R I J

theorem actual_rows {z} (hz : z ∈ support (T side)) (reached : ReachedWith Passed z) :
    TwoRows b z := by
  rw [sampled_law,mem_support_bind_iff] at hz
  obtain ⟨k,_,hs⟩ := hz
  let p := (R).parameters k
  let l := holderAt I p
  let t := holderAt J p
  let policy := (R).policy p
  have setup := (R).setup k
  obtain ⟨left,right⟩ := Privacy.PairTest.both b p ((R).installed k)
  have cyc : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1) := (R).cyclic
  change z ∈ support (real p Fixture.request hash cyc k policy l t (nonce p) (prior p) side) at hs
  rw [real_law p Fixture.request hash cyc k policy l t (nonce p) (prior p) side,
    mem_support_bind_iff] at hs
  obtain ⟨e,_,step⟩ := hs
  rw [mem_support_bind_iff] at step
  obtain ⟨f,_,out⟩ := step
  have success : ¬ (issue p k policy l.raw l.point e = none ∨
      issue p k policy t.raw t.point f = none) := by
    intro stop
    rw [refusal p Fixture.request hash cyc k policy l t (nonce p) (prior p)
      side e f stop,support_pure,Set.mem_singleton_iff] at out
    rw [out] at reached
    exact reached.2
  obtain ⟨li,ri⟩ := not_or.mp success
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp li
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp ri
  have ia := (ready_of_issue p Fixture.request k policy 1 b.g 1 1 setup left e ha).1
  have ic := (ready_of_issue p Fixture.request k policy 2 ((2 : BLSScalar) • b.g) 2 2
    setup right f hc).1
  have ea := exact_entry p k policy l.raw l.point e ha
  have ec := exact_entry p k policy t.raw t.point f hc
  change z ∈ support (onCoins p Fixture.request hash cyc k policy l t
    (nonce p) (prior p) side e f) at out
  rw [onCoins,support_map] at out
  obtain ⟨_,_,rfl⟩ := out
  refine ⟨a,c,?_,?_,?_,ea.2.2.2.1,ec.2.2.2.1,ia,ic,?_,?_,?_⟩
  · change successful p k policy (ledger l t e f) = _
    rw [ledger_log,ha,hc]
    rfl
  · change receipts p k policy l t e f = _
    simp [receipts,reply,entry,Holder.ask,ha,hc]
  · rw [ea.1,ec.1]
    rfl
  · rw [ea.2.2.2.1,ec.2.2.2.1]
    exact (by decide : (1 : ℕ) ≠ 2)
  · rw [ia,ic]
    exact (Privacy.PairTest.distinct b p).2.2
  · rw [ia,ic]
    exact (by decide : (1 : BLSScalar) ≠ 2)

omit [DecidableEq Address] in
theorem nonzero : 0 < (1 - fee) ^ 4 := by
  apply pos_iff_ne_zero.mpr
  apply pow_ne_zero
  apply ne_of_gt
  rw [tsub_pos_iff_lt,fee,ENNReal.inv_lt_one]
  exact_mod_cast (by decide : 1 < blsOrder)

theorem release_probability :
    Pr{let z ← T side}[TwoRows b z ∧ ReachedWith Passed z] = (1 - fee) ^ 4 := by
  refine Eq.trans ?_ (sampled_rates side S R I J (admitted b hash nonce prior)).2
  exact prEvent_congr_of_support _ _ _
    (fun z hz => ⟨And.right,fun hr => ⟨actual_rows b hash nonce prior side hz hr,hr⟩⟩)

theorem witnessed :
    T false =ᵈ T true ∧
      ∀ which, ∃ z ∈ support (T which), TwoRows b z ∧ ReachedWith Passed z := by
  refine ⟨sampled_privacy S R I J (admitted b hash nonce prior),fun which => ?_⟩
  refine (prEvent_pos_iff (T which) (fun z => TwoRows b z ∧ ReachedWith Passed z)).mp ?_
  rw [release_probability]
  exact nonzero

end Test


end DeviceBinding.SharpDate.Honest.Online.Common
