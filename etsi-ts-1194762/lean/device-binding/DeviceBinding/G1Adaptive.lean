-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1PriorWallet

/-! # Finite adaptive calls on a shared logical mixed table -/

namespace DeviceBinding.AcceptedTranscript.G1.Adaptive

open G2 CanonicalFourSlot Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024

abbrev Table (Device : Type) := Socket.Cache CanonicalFourSlot.Key (FieldWord × Device)

variable {S R Y Device : Type}

/-- An observer may use coins and interleaved queries before choosing a request.
It keeps prior answers and adds at most its query budget to each projection. -/
structure BoundedQueries (ask : S → Table Device → ProbComp (R × S × Table Device))
    (queries : Nat) : Prop where
  preserves : ∀ s table, ∀ out ∈ support (ask s table), ExtendsTable table out.2.2
  growth : ∀ s table (prior : PriorAddresses), prior.Covers table → ∀ out ∈ support (ask s table),
    ∃ next : PriorAddresses, next.Covers out.2.2 ∧
      next.bbs.card + next.date.card + next.nym.card ≤
        prior.bbs.card + prior.date.card + prior.nym.card + queries ∧
      next.device.length ≤ prior.device.length + queries

/-- The state can record coins and the full visible transcript. The next
request is sampled only after observing the previous output and table.
The numerical limits are public upper bounds for this round. -/
structure Step (S R Y Device : Type) where
  ask : S → Table Device → ProbComp (R × S × Table Device)
  queries : Nat
  bounded : BoundedQueries ask queries
  observe : S → R → (Y × Table Device) → S
  maxSets : Nat
  fixedLoss : ℝ≥0∞

abbrev Kernel (R Y Device : Type) := R → Table Device → ProbComp (Y × Table Device)
abbrev Record (S R Y Device : Type) := (R × S × Table Device) × (Y × Table Device)
abbrev Result (S R Y Device : Type) := List (Record S R Y Device) × S × Table Device

/-- Each call draws its own coins. The returned table becomes the next
observer's input even when the wallet's visible output denotes an abort.
The trace retains the request, observer state and both table snapshots. -/
def run (call : Kernel R Y Device) :
    List (Step S R Y Device) → S → Table Device → ProbComp (Result S R Y Device)
  | [], state, table => pure ([], state, table)
  | step :: rest, state, table => do
    let q ← step.ask state table
    let z ← call q.1 q.2.2
    let tail ← run call rest (step.observe q.2.1 q.1 z) z.2
    pure ((q, z) :: tail.1, tail.2)

/-- A support condition on requests actually reachable through the chosen
kernel. It includes the observer's private coins and every possible abort. -/
def OnPath (call : Kernel R Y Device) (good : Step S R Y Device → R → Prop) :
    List (Step S R Y Device) → S → Table Device → Prop
  | [], _, _ => True
  | step :: rest, state, table =>
    ∀ q ∈ support (step.ask state table), good step q.1 ∧
      ∀ z ∈ support (call q.1 q.2.2), OnPath call good rest (step.observe q.2.1 q.1 z) z.2

/-- Every interleaved observer action and every call preserves all earlier
replies. The final table is exactly the one at the end of the trace. -/
def Consistent : Table Device → List (Record S R Y Device) → Table Device → Prop
  | start, [], finish => finish = start
  | start, (q, z) :: rest, finish =>
    ExtendsTable start q.2.2 ∧ ExtendsTable q.2.2 z.2 ∧ Consistent z.2 rest finish

theorem run_consistent (call : Kernel R Y Device)
    (keeps : ∀ r table, ∀ z ∈ support (call r table), ExtendsTable table z.2)
    (steps : List (Step S R Y Device)) (state : S) (table : Table Device)
    {out : Result S R Y Device} (ho : out ∈ support (run call steps state table)) :
    Consistent table out.1 out.2.2 := by
  induction steps generalizing state table out with
  | nil =>
    rw [run, support_pure, Set.mem_singleton_iff] at ho
    rw [ho]
    exact rfl
  | cons step rest ih =>
    rw [run] at ho
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
    obtain ⟨q, hq, z, hz, tail, ht, rfl⟩ := ho
    exact ⟨step.bounded.preserves state table q hq, keeps _ _ z hz, ih _ _ ht⟩

end DeviceBinding.AcceptedTranscript.G1.Adaptive
