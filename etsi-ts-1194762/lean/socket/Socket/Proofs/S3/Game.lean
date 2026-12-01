-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.S3.Hybrid

/-!
# P2.6 (S3) The hybrid over the presentation queries

`hyb k` answers the oracle as the game does and the presentation queries with a counter: the first
`k` with the right credentials, the others with the left ones. `hyb 0` is the left game
(`hyb_zero`), `hyb q_p` the right game for at most `q_p` presentation queries (`hyb_last`), and
`hyb k`, `hyb (k+1)` differ in one presentation (`tv_hyb_succ`, by `tv_oneDiff` and `onePres`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {m : ℕ} {PStmt PProof : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]

/-- The guess stage's oracles. -/
abbrev GSpec (H Chal Req Out : Type) := unifSpec + (H →ₒ Chal) + ((Req × ℕ) →ₒ Option Out)

/-- The hybrid: the first `k` presentation queries on the right, the others on the left. -/
noncomputable def hyb (h : HonestT m PStmt PProof H Chal Out)
    (Adm : h.Req → h.Cred → h.Cred → Prop)
    (pairs : List (h.Cred × h.Cred)) (k : ℕ) :
    QueryImpl (GSpec H Chal h.Req Out) (StateT (Cache H Chal × ℕ) ProbComp) :=
  fun t => match t with
    | .inl t => StateT.mk fun s => (fun z => (z.1, (z.2, s.2))) <$> (roImpl t).run s.1
    | .inr q => StateT.mk fun s => (fun z => (z.1, (z.2, s.2 + 1))) <$>
        (presImplT h Adm pairs (decide (s.2 < k)) q).run s.1

omit [DecidableEq Chal] in
theorem hyb_zero (h : HonestT m PStmt PProof H Chal Out)
    (Adm : h.Req → h.Cred → h.Cred → Prop)
    (pairs : List (h.Cred × h.Cred)) {α : Type} (oa : OracleComp (GSpec H Chal h.Req Out) α)
    (s : Cache H Chal × ℕ) :
    Prod.map id Prod.fst <$> (simulateQ (hyb h Adm pairs 0) oa).run s =
      (simulateQ (roImplWith (presImplT h Adm pairs false)) oa).run s.1 := by
  refine map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (fun t s => ?_) oa s
  rcases t with t | q
  · simp [hyb, roImplWith, Functor.map_map]
  · simp [hyb, roImplWith, Functor.map_map]

omit [DecidableEq Chal] in
theorem hyb_last (h : HonestT m PStmt PProof H Chal Out)
    (Adm : h.Req → h.Cred → h.Cred → Prop)
    (pairs : List (h.Cred × h.Cred)) (qp : ℕ) (pP : (GSpec H Chal h.Req Out).Domain → Prop)
    [DecidablePred pP] (hpP : ∀ t, pP t ↔ t.isRight) {α : Type} :
    ∀ (oa : OracleComp (GSpec H Chal h.Req Out) α) (qq : ℕ) (s : Cache H Chal × ℕ),
      IsQueryBoundP oa pP qq → s.2 + qq ≤ qp →
      Prod.map id Prod.fst <$> (simulateQ (hyb h Adm pairs qp) oa).run s =
        (simulateQ (roImplWith (presImplT h Adm pairs true)) oa).run s.1 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ s _ _; simp
  | query_bind t f ih =>
    intro qq s hq hs
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with t | q
    · have h2 := hq.2
      simp only [hpP, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at h2
      simp only [hyb, roImplWith, StateT.run_mk, bind_map_left]
      exact bind_congr fun z => ih z.1 qq (z.2, s.2) (h2 z.1) hs
    · have h1 := hq.1
      have h2 := hq.2
      simp only [hpP, Sum.isRight_inr, ↓reduceIte, not_true_eq_false, false_or] at h1 h2
      have hlt : s.2 < qp := by omega
      simp only [hyb, roImplWith, StateT.run_mk, bind_map_left, hlt, decide_true]
      exact bind_congr fun z => ih z.1 (qq - 1) (z.2, s.2 + 1) (h2 z.1) (by simp; omega)

end Socket
