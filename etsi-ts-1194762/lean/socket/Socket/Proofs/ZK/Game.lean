-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZK.OneDiff

/-!
# P2.19 (S3′) The hybrid over the presentation queries, and the real game as a program

`zhyb j` answers the oracle as the game does and the presentation queries with a counter: the first
`j` simulated, the others real. From a counter at least `j` it is the real game (`zhyb_after`; so
`zhyb 0` is the real game), and `zhyb q_p` is the simulated game for at most `q_p` presentation
queries (`zhyb_last`).

`realR`: the real presentation oracle as a program against the random oracle (issue, then
present). The real game is the lazily sampled oracle run on the adversary with `realR` substituted
(`reify_run`), a program with at most `q + q_p·Q_p` oracle queries (`isQueryBoundP_reify`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  {S : StarSetting m Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]
variable {h : Honest S}

/-- The zero-knowledge game's oracles. -/
abbrev ZSpec (H Chal Req Data Out : Type) :=
  unifSpec + (H →ₒ Chal) + ((Req × Data) →ₒ Option Out)

/-- The hybrid: the first `j` presentation queries simulated, the others real. -/
noncomputable def zhyb (Z : ZKSetup h) (k : Z.K) (j : ℕ) :
    QueryImpl (ZSpec H Chal h.Req Z.Data Out) (StateT (Cache H Chal × ℕ) ProbComp) :=
  fun t => match t with
    | .inl t => StateT.mk fun s => (fun z => (z.1, (z.2, s.2))) <$> (roImpl t).run s.1
    | .inr q => StateT.mk fun s => (fun z => (z.1, (z.2, s.2 + 1))) <$>
        (Z.zkImpl k (decide (s.2 < j)) q).run s.1

omit [DecidableEq Chal] in
theorem zhyb_after (Z : ZKSetup h) (k : Z.K) (j : ℕ) {α : Type} :
    ∀ (oa : OracleComp (ZSpec H Chal h.Req Z.Data Out) α) (s : Cache H Chal × ℕ), j ≤ s.2 →
      Prod.map id Prod.fst <$> (simulateQ (zhyb Z k j) oa).run s =
        (simulateQ (roImplWith (Z.zkImpl k false)) oa).run s.1 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro s _; simp
  | query_bind t f ih =>
    intro s hs
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with t | q
    · simp only [zhyb, roImplWith, StateT.run_mk, bind_map_left]
      exact bind_congr fun z => ih z.1 (z.2, s.2) hs
    · have hlt : decide (s.2 < j) = false := by simp; omega
      simp only [zhyb, roImplWith, StateT.run_mk, bind_map_left, hlt]
      exact bind_congr fun z => ih z.1 (z.2, s.2 + 1) (by simp; omega)

omit [DecidableEq Chal] in
theorem zhyb_last (Z : ZKSetup h) (k : Z.K) (qp : ℕ) {α : Type} :
    ∀ (oa : OracleComp (ZSpec H Chal h.Req Z.Data Out) α) (qq : ℕ) (s : Cache H Chal × ℕ),
      IsQueryBoundP oa (· matches .inr _) qq → s.2 + qq ≤ qp →
      Prod.map id Prod.fst <$> (simulateQ (zhyb Z k qp) oa).run s =
        (simulateQ (roImplWith (Z.zkImpl k true)) oa).run s.1 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ s _ _; simp
  | query_bind t f ih =>
    intro qq s hq hs
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with t | q
    · simp only [zhyb, roImplWith, StateT.run_mk, bind_map_left]
      exact bind_congr fun z => ih z.1 qq (z.2, s.2) (by simpa using hq.2 z.1) hs
    · have h1 : 0 < qq := hq.1.resolve_left (by simp)
      have hlt : s.2 < qp := by omega
      simp only [zhyb, roImplWith, StateT.run_mk, bind_map_left, hlt, decide_true]
      exact bind_congr fun z => ih z.1 (qq - 1) (z.2, s.2 + 1) (by simpa using hq.2 z.1)
        (by simp; omega)

open Classical in
/-- The real presentation oracle as a program against the random oracle. -/
noncomputable def realR (Z : ZKSetup h) (k : Z.K) :
    QueryImpl (ZSpec H Chal h.Req Z.Data Out) (OracleComp (unifSpec + (H →ₒ Chal))) :=
  fun t => match t with
    | .inl t => liftM ((unifSpec + (H →ₒ Chal)).query t)
    | .inr q => if Z.Adm q.1 q.2 then
        liftComp (Z.issue k q.2) (unifSpec + (H →ₒ Chal)) >>= fun cred => h.present q.1 cred
      else pure none

omit [DecidableEq Chal] in
theorem reify_run (Z : ZKSetup h) (k : Z.K) {α : Type} :
    ∀ (oa : OracleComp (ZSpec H Chal h.Req Z.Data Out) α) (σ : Cache H Chal),
      (simulateQ (roImplWith (Z.zkImpl k false)) oa).run σ =
        (simulateQ roImpl (simulateQ (realR Z k) oa)).run σ := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro σ; simp
  | query_bind t f ih =>
    intro σ
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have e : ((roImplWith (Z.zkImpl k false)) t).run σ =
        (simulateQ roImpl (realR Z k t)).run σ := by
      rcases t with t | q
      · simp [roImplWith, realR]
      · by_cases ha : Z.Adm q.1 q.2
        · simp only [roImplWith, realR, ZKSetup.zkImpl, ha, ↓reduceIte, Bool.false_eq_true,
            StateT.run_bind, StateT.run_lift, simulateQ_bind, roImpl_liftComp, bind_map_left,
            bind_assoc, pure_bind]
        · simp only [roImplWith, realR, ZKSetup.zkImpl, ha, ↓reduceIte, simulateQ_pure]
    rw [e]
    exact bind_congr fun z => ih z.1 z.2

omit [DecidableEq H] [DecidableEq Chal] [SampleableType Chal] in
theorem isQueryBoundP_reify (Z : ZKSetup h) (k : Z.K) {Qp : ℕ}
    (hQ : ∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp) {α : Type} :
    ∀ (oa : OracleComp (ZSpec H Chal h.Req Z.Data Out) α) (qr qq : ℕ),
      IsQueryBoundP oa (· matches .inl (.inr _)) qr → IsQueryBoundP oa (· matches .inr _) qq →
      IsQueryBoundP (simulateQ (realR Z k) oa) (· matches .inr _) (qr + qq * Qp) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _ _; simp
  | query_bind t f ih =>
    intro qr qq hr hp
    rw [isQueryBoundP_query_bind_iff] at hr hp
    simp only [simulateQ_bind, simulateQ_spec_query]
    rcases t with (c | x) | q
    · simp only [realR]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp), fun u => by
        simpa using ih u qr qq (by simpa using hr.2 u) (by simpa using hp.2 u)⟩
    · simp only [realR]
      rw [isQueryBoundP_query_bind_iff]
      have h0 : 0 < qr := hr.1.resolve_left (by simp)
      refine ⟨Or.inr (by omega), fun u => ?_⟩
      have := ih u (qr - 1) qq (by simpa using hr.2 u) (by simpa using hp.2 u)
      simp only [↓reduceIte]
      exact this.mono (by omega)
    · have h0 : 0 < qq := hp.1.resolve_left (by simp)
      have hR : IsQueryBoundP (realR Z k (.inr q)) (· matches .inr _) Qp := by
        simp only [realR]
        split_ifs
        · have := isQueryBoundP_bind (isQueryBoundP_liftComp_zero (H := H) (Chal := Chal)
            (Z.issue k q.2)) fun cred _ => hQ q.1 cred
          rw [zero_add] at this
          exact this
        · simp
      refine (isQueryBoundP_bind hR fun u _ =>
        ih u qr (qq - 1) (by simpa using hr.2 u) (by simpa using hp.2 u)).mono ?_
      have : (qq - 1) * Qp + Qp = qq * Qp := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
      omega

end Socket
