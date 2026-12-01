-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Extractor
import Star.Table.Core

/-!
# P1.2 The star algorithm with compatibility, as Theorem A's rounds

For a centre `c` and its base output `b`, proof `i`'s compatible round (`croundAt`) is Theorem A's
round (`Star.roundAt`) for the verifier `verB ver compat c b`: proof `i`'s verifier and, at its
base position `j`, compatibility with `c j`. So every lemma of `lean/star` about one round
(`roundAt_isSome`, `roundAt_sound`, `expectedCalls_roundAt_le`) and about the rounds in sequence
(`untilFail_*`) applies with that verifier, and `run_compatCore` is `run_starCore`'s analogue.
-/

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P m' : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
  (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)
  (compat : Fin m' → Chal → Chal → Bool)

/-- The verifier of the compatible round around centre `c` with base `b`: proof `i`'s verifier
and, at its base position, compatibility with the centre's value. -/
def verB (c : Fin P → Chal) (b : α) : Fin m' → α → Chal → Bool := fun i a x =>
  ver i a x && match idx i b with
    | some j => compat i (c j) x
    | none => true

omit [DecidableEq Chal] [Fintype Chal] in
theorem cchild_eq (c : Fin P → Chal) (b : α) (i : Fin m') (j : Fin P) (hj : idx i b = some j) :
    cchild (α := α) idx ver compat i c j = child idx (verB idx ver compat c b) i c j := by
  funext x
  simp only [cchild, child, verB, hj, Bool.and_eq_true]

/-- **The compatible round is Theorem A's round** for `verB`. -/
theorem croundAt_eq (c : Fin P → Chal) (b : α) (i : Fin m') :
    croundAt idx ver compat c b i = roundAt idx (verB idx ver compat c b) c b i := by
  unfold croundAt roundAt
  cases hj : idx i b with
  | none => rfl
  | some j =>
      simp only [cpoolRound, poolRound]
      rw [cchild_eq idx ver compat c b i j hj]

/-- **The star algorithm with compatibility on a table.** -/
theorem run_compatCore [SampleableType Chal] :
    (simulateQ (coins (S := ℕ) + counted T) (compatCore acc idx ver compat)).run 0 =
      ($ᵗ (Fin P → Chal) : ProbComp (Fin P → Chal)) >>= fun c =>
        if acc c (T c) = true then
          (fun z => (z.1.map fun rs => (c, T c, rs), z.2)) <$>
            (simulateQ (coins (S := ℕ) + counted T)
              (untilFail (roundAt idx (verB idx ver compat c (T c)) c (T c)))).run 1
        else pure (none, 1) := by
  simp only [compatCore, simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left,
    coins_run, bind_map_left]
  refine bind_congr fun c => ?_
  simp only [look, QueryImpl.simulateQ_add_liftM_query_right, counted, StateT.run_bind,
    StateT.run_modify, StateT.run_pure, pure_bind]
  have hr : croundAt idx ver compat c (T c) = roundAt idx (verB idx ver compat c (T c)) c (T c) :=
    funext fun i => croundAt_eq idx ver compat c (T c) i
  split_ifs <;> simp [simulateQ_map, StateT.run_map, hr]

end Socket
