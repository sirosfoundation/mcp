-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.JointRecovery
import Socket.Credential.InitialLimit

/-! # Operational replay limit keeping all original verifier answers

The first call is compulsory and counts once. The remaining n calls
are shared between all entries. A refusal discards only the siblings. -/

open OracleComp OracleSpec ENNReal Rewinding AnswerTape
namespace Socket.Credential.Trace
open Star FirstAccepting

open Socket.FirstAccepting.RunLimit

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
  (S : StarSetting m Stmt Proof Commit H Chal Out)
  (κ : Fin m → PairSlot Chal)

noncomputable def siblings {q : ℕ} (c : Fin (q+m) → Chal) (b : RunOut m q Out) :
    OracleComp (LookupSpec (q+m) Chal (RunOut m q Out))
      (Option (Out × (∀ i, Proof i))) := do
  if accRun S c b then
    let rs ← untilFail (roundAt (fun i r => r.idx i) (verRun S) c b)
    let t := (rs.map fun siblings => (c,b,siblings)).filter
      (keep (fun i r => r.idx i) (fun i => (κ i).compat))
    pure (t.map (algOut S))
  else pure none

omit [DecidableEq H] in
theorem split_algorithm (q : ℕ) :
    algorithm S κ q = (do
      let c ← liftComp ($ᵗ (Fin (q + m) → Chal)) (LookupSpec (q+m) Chal (RunOut m q Out))
      let b ← look c
      let r ← siblings S κ c b
      pure (recover c b,r)) := by
  unfold algorithm siblings
  apply bind_congr
  intro c
  apply bind_congr
  intro b
  split <;> simp

noncomputable def capped (q n : ℕ) :
    OracleComp (LookupSpec (q+m) Chal (RunOut m q Out))
      ((Out × (Fin m → Chal)) × Option (Out × (∀ i, Proof i))) := do
  let c ← liftComp ($ᵗ (Fin (q + m) → Chal)) (LookupSpec (q+m) Chal (RunOut m q Out))
  let b ← look c
  let r ← stop n none (siblings S κ c b)
  pure (recover c b,r)

omit [DecidableEq H] in
theorem capped_budget (q n : ℕ) :
    IsQueryBoundP (capped S κ q n) (fun t => t.isRight = true) (n+1) := by
  apply draw_bound
  intro c
  unfold look
  change IsQueryBoundP (liftM ((LookupSpec (q+m) Chal (RunOut m q Out)).query (.inr c)) >>= _) _ _
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr (by omega), fun b => ?_⟩
  simp only [Sum.isRight_inr, ite_true, Nat.add_sub_cancel]
  exact isQueryBoundP_bind (n := n) (m := 0) (budget _ _ n)
    (fun _ _ => isQueryBoundP_pure _ _ 0)



noncomputable def cappedReplay (q n : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :=
  fixedTape.attempt (posRun S P q) (capped S κ q n)

theorem capped_law (q n : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :
    cappedReplay S κ q n P =ᵈ keepOriginal (n+1) <$> replay S κ q P := by
  change execute fixedTape (posRun S P q) (capped S κ q n) _ 0 =ᵈ
      keepOriginal (n+1) <$> execute fixedTape (posRun S P q) (algorithm S κ q) _ 0
  rw [capped, split_algorithm, execute_draw, execute_draw, map_bind]
  refine EvalDistEq.bind_right _ fun c => ?_
  have e : (look c : OracleComp (LookupSpec (q+m) Chal (RunOut m q Out)) _) =
      liftM ((LookupSpec (q+m) Chal (RunOut m q Out)).query (.inr c)) := rfl
  rw [e,execute_call, execute_call, map_bind]
  refine EvalDistEq.bind_right _ fun b => ?_
  rw [execute_finish, execute_finish, Functor.map_map]
  have h := law fixedTape (posRun S P q)
    (siblings S κ c b.1) none b.2.1 1 n
  rw [Nat.add_comm 1 n] at h
  refine EvalDistEq.trans (h.map _) ?_
  rw [Functor.map_map]
  refine EvalDistEq.of_forall_prEvent_eq fun pred => ?_
  rw [prEvent_map, prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z _ => ?_
  by_cases over : n+1 < z.2
  · simp [clip,keepOriginal,over]
  · simp [clip,keepOriginal,over]

end Socket.Credential.Trace
