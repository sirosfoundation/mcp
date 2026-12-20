-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestRawAlias

/-! Exact disjoint accounting in the existing sampled setup game.
The extra term requires acceptance, the actual successful composition
witness and a distinct raw alias at its returned holder and value.
This is a scored event, with no new oracle client or signing call. -/

namespace DeviceBinding.SharpDate.Keyed.Sample.Setup
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Honest.Online OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {I Msg St N : Type} (R : Registration Msg) (V : Strategy Msg St N) (r : Trial Msg N)

def AliasEvent : Prop :=
  let p := R.parameters r.1.1
  let n := V.nonce p r.1.2.2.1
  let d := V.request p
  let saved := r.1.2.2.2
  Replay.Accepted p d n V.hash r.1.1 saved.1 ∧
  FramedAlias p d n V.hash r.1.1 (R.policy p) r.1.2.1 saved

theorem alias_disjoint (miss : FrameMiss R V r) : ¬ AliasEvent R V r :=
  fun bad => miss.2 bad.2.1

theorem alias_subset (bad : AliasEvent R V r) : Uncertain R r :=
  alias_uncertain _ _ _ _ _ _ _ _ bad.2

theorem raw_partition
    (rows : ∀ a ∈ r.1.2.1, Honest.Logged (R.parameters r.1.1) r.1.1
      (R.policy (R.parameters r.1.1)) a.raw a.input.1 a) :
    RawMiss R V r ↔ FrameMiss R V r ∨ AliasEvent R V r := by
  constructor
  · intro miss
    by_cases h : FrameMiss R V r
    · exact .inl h
    · refine .inr ⟨miss.1,?_⟩
      by_contra clear
      exact miss.2 ((unique_iff_no_alias _ _ _ _ _ _ _ _ rows).mpr
        ⟨Classical.byContradiction fun no => h ⟨miss.1,no⟩,clear⟩)
  · rintro (fail | bad)
    · exact ⟨fail.1,fun ok => fail.2 ok.1⟩
    · exact ⟨bad.1,alias_not_unique _ _ _ _ _ _ _ _ bad.2⟩

private theorem disjoint_sum {A : Type} (X : ProbComp A) (f g : A → Prop)
    (disjoint : ∀ z, f z → ¬ g z) :
    Pr{let z ← X}[f z ∨ g z] = Pr{let z ← X}[f z] + Pr{let z ← X}[g z] := by
  classical
  rw [prEvent_eq_tsum_ite,prEvent_eq_tsum_ite X f,prEvent_eq_tsum_ite X g,
    ← tsum_add]
  refine tsum_congr fun z => ?_
  by_cases h : f z
  · simp [h,disjoint z h]
  · simp [h]

variable (draw : ProbComp I) (reg : I → Registration Msg)
    [DecidableEq Address] [SampleableType N]
    (q₂ : ℕ) (limit : Option ℕ)
local notation "T" => trial draw reg V q₂ limit
local notation "O" => reference draw reg V
local notation "A" => reporterAt V q₂ limit

noncomputable def aliasMass : ℝ≥0∞ :=
  Pr{let z ← T}[AliasEvent z.1 V z.2]

local notation "M" => aliasMass V draw reg q₂ limit

theorem alias_le_uncertain :
    M ≤ Pr{let z ← T}[Uncertain z.1 z.2] :=
  prEvent_mono _ _ _ fun z => alias_subset z.1 V z.2

variable [Fintype N] (q₁ s : ℕ) (h : ∀ i, Budgets (reg i) V q₁ q₂ s)
local notation "B" => allowance draw reg V q₂ limit q₁
include h

theorem raw_probability :
    Pr{let z ← T}[RawMiss z.1 V z.2] =
      Pr{let z ← T}[FrameMiss z.1 V z.2] + M := by
  refine Eq.trans ?_ (disjoint_sum (T) (fun z => FrameMiss z.1 V z.2)
    (fun z => AliasEvent z.1 V z.2)
    (fun z => alias_disjoint z.1 V z.2))
  apply prEvent_congr_of_support
  exact fun z hz => raw_partition z.1 V z.2 (ledger draw reg V q₂ limit q₁ s h z hz).1

theorem raw_bound :
    Pr{let z ← T}[RawMiss z.1 V z.2] ≤ B + M :=
  (raw_probability V draw reg q₂ limit q₁ s h).trans_le
    (add_le_add (bad_event draw reg V q₂ limit q₁ s h) le_rfl)

theorem raw_recovery_scoped
    (clear : ∀ z ∈ support T, ¬ AliasEvent z.1 V z.2) :
    Pr{let z ← T}[RawMiss z.1 V z.2] ≤ B := by
  have zero : M = 0 := (prEvent_eq_zero_iff _ _).mpr clear
  exact (raw_bound V draw reg q₂ limit q₁ s h).trans_eq (by rw [zero,add_zero])

theorem recovery_with_alias :
    ((fun z => (z.1,forget z.2)) <$> T =ᵈ O) ∧
    (∀ z ∈ support (T), History z.1 V s z.2) ∧
    Pr{let z ← T}[FrameMiss z.1 V z.2] ≤ B ∧
    Pr{let z ← T}[RawMiss z.1 V z.2] ≤ B + M ∧
    Pr{let z ← O}[NoRow z.1 V z.2] ≤ B ∧
    Runs q₂ limit (Prod.snd <$> T) ∧
    (∀ i p, (reg i).Installed p → ∀ {U : Type} (f : Option Report → U),
      IsQueryBoundP (projectClient A f p) (fun u => u.isRight = true) s) := by
  obtain ⟨law,hist,frame,rest⟩ := recovery draw reg V q₂ limit q₁ s h
  exact ⟨law,hist,frame,raw_bound V draw reg q₂ limit q₁ s h,rest⟩

end DeviceBinding.SharpDate.Keyed.Sample.Setup
