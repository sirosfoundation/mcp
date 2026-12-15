-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.FirstAcceptingRunLimit
import Socket.Credential.InitialLimit

/-! # A bounded first-accepting extractor preserving the original on cutoff -/

open OracleComp OracleSpec Rewinding AnswerTape
namespace Socket.FirstAccepting.RunLimit
open Star

variable {m : ℕ} {Chal : Type} [DecidableEq Chal] [Fintype Chal]
    {Stmt Proof Commit : Fin m → Type} {H Out : Type} [SampleableType Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : (i : Fin m) → PairSlot Chal)

noncomputable def limited (q n : ℕ) :
    OracleComp (LookupSpec (q + m) Chal (RunOut m q Out))
      (Out × Option (Out × ((i : Fin m) → Proof i))) := do
  let c ← liftComp ($ᵗ (Fin (q + m) → Chal)) (LookupSpec (q + m) Chal (RunOut m q Out))
  let b ← look c
  let rs ← stop n none (rounds (accRun S) (fun i r => r.idx i) (verRun S) c b)
  let z := finish (fun i r => r.idx i) (fun i => (κ i).compat) c b rs
  pure (z.1.out, z.2.map (algOut S))

theorem limited_budget (q n : ℕ) :
    IsQueryBoundP (limited S κ q n) (fun t => t.isRight = true) (n+1) := by
  apply draw_bound
  intro c
  unfold look
  change IsQueryBoundP (liftM ((LookupSpec (q+m) Chal (RunOut m q Out)).query (.inr c)) >>= _) _ _
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr (by omega), fun b => ?_⟩
  simp only [Sum.isRight_inr, ite_true, Nat.add_sub_cancel]
  exact isQueryBoundP_bind (n := n) (m := 0) (budget _ _ n)
    (fun _ _ => isQueryBoundP_pure _ _ 0)

variable [DecidableEq H] [Inhabited Chal]

noncomputable def extractLimited (q n : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :=
  fixedTape.attempt (posRun S P q) (limited S κ q n)

theorem limited_law (q n : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :
    extractLimited S κ q n P =ᵈ keepOriginal (n+1) <$> extractWithCenter S κ q P := by
  change execute fixedTape (posRun S P q) (limited S κ q n) _ 0 =ᵈ
      keepOriginal (n+1) <$> execute fixedTape (posRun S P q) (algWithCenter S κ q) _ 0
  rw [limited, algWithCenter, execute_draw, execute_draw, map_bind]
  refine EvalDistEq.bind_right _ fun c => ?_
  have e : (look c : OracleComp (LookupSpec (q+m) Chal (RunOut m q Out)) _) =
      liftM ((LookupSpec (q+m) Chal (RunOut m q Out)).query (.inr c)) := rfl
  rw [e,execute_call, execute_call, map_bind]
  refine EvalDistEq.bind_right _ fun b => ?_
  dsimp only
  rw [execute_finish, execute_finish, Functor.map_map]
  have h := law fixedTape (posRun S P q)
    (rounds (accRun S) (fun i r => r.idx i) (verRun S) c b.1) none b.2.1 1 n
  rw [Nat.add_comm 1 n] at h
  refine EvalDistEq.trans (h.map _) ?_
  rw [Functor.map_map]
  refine EvalDistEq.of_forall_prEvent_eq fun pred => ?_
  rw [prEvent_map, prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z _ => ?_
  by_cases over : n+1 < z.2
  · simp [clip,keepOriginal,finish,over]
  · simp [clip,keepOriginal,finish,over]

end Socket.FirstAccepting.RunLimit
