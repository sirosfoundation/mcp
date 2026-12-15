-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Decoration

/-! # Keep the wallet's final table before the challenge reader runs
The observer may ignore the final verifier lookups on a failed wallet
without deleting any prior wallet call. All verifier queries are counted. -/

namespace Socket.Credential.Decoration
open Star OracleComp OracleSpec

variable {H A Out : Type} {m : ℕ}
    (keys : Out → Fin m → H)
    (wallet : OracleComp (ProverSpec H A) Out)

def observed : OracleComp (ProverSpec H A) (Out × (Fin m → A)) := do
  let o ← wallet
  let a ← WordReader.collect (keys o)
  pure (o,a)

theorem observed_calls (q : ℕ) (limit : IsQueryBoundP wallet (· matches .inr _) q) :
    IsQueryBoundP (observed keys wallet) (· matches .inr _) (q+m) := by
  refine isQueryBoundP_bind limit fun o _ => ?_
  refine isQueryBoundP_bind (n := m) (m := 0) ?_ (fun _ _ => isQueryBoundP_pure _ _ _)
  exact (isQueryBoundP_congr_pred fun i => by cases i <;> rfl).mp (WordReader.calls _)

variable [DecidableEq H] [SampleableType A]
    (start : Cache H A)

abbrev Checkpoint (H A Out : Type) (m : ℕ) :=
  (Out × Cache H A) × ((Fin m → A) × Cache H A)

def checkpoint : ProbComp (Checkpoint H A Out m) := do
  let r ← (simulateQ roImpl wallet).run start
  let t ← (simulateQ roImpl (WordReader.collect (keys r.1))).run r.2
  pure (r,t)

theorem before_check :
    Prod.fst <$> checkpoint keys wallet start =ᵈ (simulateQ roImpl wallet).run start := by
  simp only [checkpoint,map_bind,map_pure]
  have B : (((simulateQ roImpl wallet).run start) >>= fun x => pure x) =ᵈ
      (simulateQ roImpl wallet).run start := by simp
  refine EvalDistEq.trans ?_ B
  refine EvalDistEq.bind_right ((simulateQ roImpl wallet).run start) fun x => ?_
  exact EvalDistEq.bind_const ((simulateQ roImpl
    (WordReader.collect (keys x.1))).run x.2) (pure x)

theorem after_check :
    (fun z => ((z.1.1,z.2.1),z.2.2)) <$> checkpoint keys wallet start =
      (simulateQ roImpl (observed keys wallet)).run start := by
  simp only [checkpoint,observed,map_bind,map_pure,simulateQ_bind,
    StateT.run_bind,simulateQ_pure,StateT.run_pure]

theorem forget_check :
    (fun z => (z.1.1,z.2.1)) <$> checkpoint keys wallet start =
      original keys start wallet := by
  simp only [checkpoint,map_bind,map_pure,original,WordReader.steps]

end Socket.Credential.Decoration
