-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ReplayAuxiliarySchedule

/-! # The complete counted tape schedule with auxiliary queries -/

namespace DeviceBinding.Signing.ReplayAuxiliary

open OracleComp OracleSpec Rewinding

variable {E K V Key Answer Out : Type} {Aux : OracleSpec E}

private def tapeCountOpenImpl (pass : Key → OracleComp (Table.Spec K V + Aux) Answer) :
    QueryImpl (OpenSchedule Key Answer Aux) (StateT (fixedTape.World × Nat) (OracleComp (Table.Spec K V + Aux)))
  | .inl (.inl n) => StateT.lift ((Table.Spec K V + Aux).query (.inl (.inl n)))
  | .inl (.inr key) => fun (world, n) =>
      (fun z => (z.1, z.2.1, n + 1)) <$>
        (simulateQ (relay Signing.fixedTapePassImpl) (pass key)).run (world, fixedTape.begin)
  | .inr extra => StateT.lift ((Table.Spec K V + Aux).query (.inr extra))

/-- Drive the unchanged tape and counted complete passes, allowing extra
queries in the callbacks and between them. -/
def tapeCountOpen (pass : Key → OracleComp (Table.Spec K V + Aux) Answer)
    (P : OracleComp (OpenSchedule Key Answer Aux) Out) : OracleComp (Table.Spec K V + Aux) (Out × Nat) :=
  (fun z => (z.1, z.2.2)) <$> (simulateQ (tapeCountOpenImpl pass) P).run (fixedTape.empty, 0)

/-- The extra port specializes to the exact original fixed-tape schedule,
including the count of all completed passes. -/
theorem tapeCountOpen_fixed (answers : (t : Aux.Domain) → Aux.Range t)
    (pass : Key → OracleComp (Table.Spec K V + Aux) Answer)
    (P : OracleComp (OpenSchedule Key Answer Aux) Out) :
    simulateQ (resolve answers) (tapeCountOpen pass P) =
      fixedTapeSchedule (fun key => simulateQ (resolve answers) (pass key)) (simulateQ (resolve answers) P) := by
  unfold tapeCountOpen fixedTapeSchedule
  rw [simulateQ_map]
  congr 1
  generalize (fixedTape.empty, (0 : Nat)) = st
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    rcases t with (n | key) | extra
    · simp only [tapeCountOpenImpl, countedFixedTapePass, StateT.run_lift, resolve,
        simulateQ_bind, simulateQ_spec_query, simulateQ_pure, bind_assoc, pure_bind]
      exact bind_congr fun coin => ih coin st
    · obtain ⟨world, n⟩ := st
      change simulateQ (resolve answers)
        ((fun z => (z.1, z.2.1, n + 1)) <$>
          (simulateQ (relay Signing.fixedTapePassImpl) (pass key)).run (world, fixedTape.begin)) >>= _ = _
      simp only [simulateQ_map, relay_fixed, resolve, simulateQ_spec_query]
      have hf : (countedFixedTapePass (fun key => simulateQ (resolve answers) (pass key)) (.inr key)).run (world, n) =
          (fun z => (z.1, z.2.1, n + 1)) <$>
            (simulateQ Signing.fixedTapePassImpl (simulateQ (resolve answers) (pass key))).run
              (world, fixedTape.begin) := by
        change (fun (z : Answer × fixedTape.World) => (z.1, z.2, n + 1)) <$>
          ((fun (z : Answer × (fixedTape.World × fixedTape.Cursor)) => (z.1, z.2.1)) <$>
            (simulateQ Signing.fixedTapePassImpl (simulateQ (resolve answers) (pass key))).run
              (world, fixedTape.begin)) = _
        rw [Functor.map_map]
      rw [hf]
      exact bind_congr fun z => ih z.1 z.2
    · simp only [tapeCountOpenImpl, StateT.run_lift, resolve, simulateQ_bind, simulateQ_spec_query,
        simulateQ_pure, pure_bind]
      exact ih (answers extra) st

end DeviceBinding.Signing.ReplayAuxiliary
