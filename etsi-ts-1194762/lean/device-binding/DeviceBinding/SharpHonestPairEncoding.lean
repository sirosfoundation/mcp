-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestRawAliasBound
import DeviceBinding.SharpHonestRawExample
import DeviceBinding.SharpPrivacyFixture

/-! The two-holder registration admits only a restriction of the
already injective fixture policy at each point. No restriction on
adversarial clients or on successful rows is needed to rule out the
raw-alias event at this registration. -/

namespace DeviceBinding.SharpDate.Privacy.PairTest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal Honest.Online
open Keyed.Sample Keyed.Sample.Setup

set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable (b : Fixture.Basis)
local notation "R" => registration b

theorem policy_injective (p : Parameters) (pk : BlsG1) :
    RawAt.InjectiveAt ((R).policy p) pk := by
  change RawAt.InjectiveAt (policy b p) pk
  unfold policy
  split
  · exact RawAt.Test.fixture_injective pk
  · intro m n v hm hn em en
    refine RawAt.Test.fixture_injective pk m n v ?_ ?_ em en
    · exact decide_eq_true (Nat.le_trans (of_decide_eq_true hm).1 (by decide : 2 ≤ 3))
    · exact decide_eq_true (Nat.le_trans (of_decide_eq_true hn).1 (by decide : 2 ≤ 3))

variable {I St N : Type} (V : Strategy ℕ St N)

theorem no_alias (r : Trial ℕ N) : ¬ AliasEvent (R) V r := by
  intro bad
  exact alias_subset (R) V r bad (fun a _ => policy_injective b _ a.input.1)

variable (draw : ProbComp I) (test : I → Fixture.Basis) [DecidableEq Address]
    [SampleableType N] (q₂ : ℕ) (limit : Option ℕ)
local notation "reg" => fun i => registration (test i)

theorem alias_zero : aliasMass V draw (reg) q₂ limit = 0 := by
  refine (prEvent_eq_zero_iff _ _).mpr ?_
  intro z hz
  rw [trial,joint,mem_support_bind_iff] at hz
  obtain ⟨i,_,hz⟩ := hz
  rw [support_map] at hz
  obtain ⟨r,_,rfl⟩ := hz
  exact no_alias (test i) V r

theorem raw_eq_frame [Fintype N] (q₁ s : ℕ)
    (h : ∀ i, Budgets ((reg) i) V q₁ q₂ s) :
    Pr{let z ← trial draw (reg) V q₂ limit}[RawMiss z.1 V z.2] =
    Pr{let z ← trial draw (reg) V q₂ limit}[FrameMiss z.1 V z.2] := by
  rw [raw_probability V draw (reg) q₂ limit q₁ s h,alias_zero,add_zero]

end DeviceBinding.SharpDate.Privacy.PairTest
