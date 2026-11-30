-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.Verify
import Agm.Proofs.EnvFaithful

/-!
# P5.3 The tracked rows describe the received elements

For an explained environment `X` with right rows (`Faithful`), the tracked run `X.track g t` keeps
`TrackInv`: the received elements are the rows' values `rowEval ρ g t`, in order. A hash step
changes neither; an environment step appends the new elements and their rows. So at the end of
a run (`track_algRunSt`, `track_relRun`), a relation `v` among the received elements has a
vanishing translation value (`rowEval_translate`, `relOf_isRelation`).
-/

namespace Agm

open OracleComp OracleSpec GroupModel.Interaction Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out E ι : Type} {ER : E → Type}
variable [DecidableEq F] [DecidableEq H] [DecidableEq G] [Fintype ι]

/-- The received elements are the values of the tracked rows. -/
def TrackInv (g : G) (t : ι → G) {σ : Type} (st : GState F G H (σ × List (Option ι → F))) :
    Prop :=
  st.basis = st.envState.2.map fun ρ => rowEval ρ g t

omit [DecidableEq F] in
/-- One handler step keeps `TrackInv`. -/
theorem handler_track (A : AlgStarSetting F G m Stmt Proof Commit H Out) (X : ExplEnv F G E ι ER)
    (hX : X.Faithful) (g : G) (t : ι → G) (st : GState F G H (X.track g t).σ)
    (hst : TrackInv g t st) (q : Explained F (Req H E) (Grp G))
    (y : Message (Reply F ER q.value.data) (Grp G) × GState F G H (X.track g t).σ)
    (h : y ∈ support ((handler A (X.track g t) q).run st)) : TrackInv g t y.2 := by
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | hash hh =>
      simp only [handler, StateT.run] at h
      split at h
      · simp only [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact hst
      · obtain ⟨c, _, h⟩ := (mem_support_bind_iff _ _ _).mp h
        simp only [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact hst
  | env r =>
      simp only [handler, StateT.run] at h
      obtain ⟨⟨⟨rep, gs⟩, σ'⟩, hstep, h⟩ := (mem_support_bind_iff _ _ _).mp h
      simp only [support_pure, Set.mem_singleton_iff] at h
      subst h
      simp only [ExplEnv.track, StateT.run] at hstep
      obtain ⟨⟨⟨rep0, gs0⟩, s'⟩, hs, hstep⟩ := (mem_support_bind_iff _ _ _).mp hstep
      simp only [support_pure, Set.mem_singleton_iff] at hstep
      obtain ⟨⟨-, rfl⟩, rfl⟩ := hstep
      have hrows := hX.2 g t r st.envState.1 _ hs
      simp only [TrackInv] at hst ⊢
      rw [hst, List.map_append, List.map_map]
      congr 1
      exact (List.map_congr_left fun p hp => hrows p hp).symm

omit [DecidableEq F] in
/-- A whole simulated run keeps `TrackInv`. -/
theorem simulate_track (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (X : ExplEnv F G E ι ER) (hX : X.Faithful) (g : G) (t : ι → G) {α : Type}
    (prog : OracleComp (explainedSpec F (Grp G) (Req H E) (Reply F ER)) α)
    (st : GState F G H (X.track g t).σ) (hst : TrackInv g t st)
    (y : α × GState F G H (X.track g t).σ)
    (h : y ∈ support ((simulateQ (handler A (X.track g t)) prog).run st)) : TrackInv g t y.2 := by
  induction prog using OracleComp.inductionOn generalizing st y with
  | pure v =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
      subst h
      exact hst
  | query_bind q next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at h
      obtain ⟨⟨reply, st'⟩, hr, h⟩ := (mem_support_bind_iff _ _ _).mp h
      exact ih reply st' (handler_track A X hX g t st hst q _ hr) y h

omit [DecidableEq F] in
/-- The verifier's loop keeps the received elements and the environment state. -/
theorem loop_keep (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type} :
    ∀ (n : ℕ) (hs : Fin n → H) (st : GState F G H σ) (ω : Fin n → F) (st' : GState F G H σ),
      (ω, st') ∈ support ((loop A hs).run st) → st'.basis = st.basis ∧ st'.envState = st.envState
  | 0, hs, st, ω, st', h => by
      simp only [loop, seqFin, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  | n + 1, hs, st, ω, st', h => by
      simp only [loop, seqFin, StateT.run_bind, StateT.run_pure] at h
      obtain ⟨⟨a, st1⟩, h1, h⟩ := (mem_support_bind_iff _ _ _).mp h
      obtain ⟨⟨r, st2⟩, h2, h⟩ := (mem_support_bind_iff _ _ _).mp h
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨-, hst⟩ := h
      obtain ⟨hb2, he2⟩ := loop_keep A n (fun i => hs i.succ) st1 r st2 h2
      rw [hst]
      rcases verifyAt_spec A (hs 0) st a st1 h1 with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨hb2, he2⟩
      · exact ⟨hb2, he2⟩

/-- **At the end of a tracked run**, the received elements are the rows' values. -/
theorem track_algRunSt (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (X : ExplEnv F G E ι ER) (hX : X.Faithful) (g : G) (t : ι → G) {Inp : Type}
    (P : AlgProver F G H E ER Inp Out) (inp : Inp) (z : AlgResult A × (X.track g t).σ)
    (hz : z ∈ support (algRunSt A (X.track g t) P inp ((X.gens g t).map Prod.fst))) :
    z.1.basis = z.2.2.map fun ρ => rowEval ρ g t := by
  simp only [algRunSt] at hz
  obtain ⟨σ₀, h0, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨⟨out, st⟩, h1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨⟨ω, st'⟩, h2, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  simp only [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  simp only [ExplEnv.track] at h0
  obtain ⟨s, _, h0⟩ := (mem_support_bind_iff _ _ _).mp h0
  simp only [support_pure] at h0
  subst h0
  have hinit : TrackInv g t (⟨(X.gens g t).map Prod.fst, fun _ => none,
      (s, (X.gens g t).map Prod.snd)⟩ : GState F G H (X.track g t).σ) := by
    simp only [TrackInv, List.map_map]
    exact List.map_congr_left fun p hp => (hX.1 g t p hp).symm
  have hst := simulate_track A X hX g t _ _ hinit (out, st) h1
  obtain ⟨hb, he⟩ := loop_keep A m _ st ω st' h2
  show st'.basis = st'.envState.2.map fun ρ => rowEval ρ g t
  rw [hb, he]
  exact hst

end Agm
