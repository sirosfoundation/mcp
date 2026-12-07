-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.IssuanceLog
import Agm.Proofs.R2Proof

namespace Agm.Bbs

open OracleComp OracleSpec

variable {F Lbl : Type} [Field F] [DecidableEq F]

/-- Every issued vector has an observed response, and every observation agrees with the cache.
The outer option distinguishes a failed request from a vector that was never requested. -/
def IssueHistoryInv (x : F) (s : HState F Lbl) (history : List (IssueAttempt F)) : Prop :=
  ∀ a, a ∈ history ↔
    (s.eCache a.messages).map (fun e => if x + e = 0 then none else some e) = some a.reply

private theorem issueHistory_cached {x : F} {s : HState F Lbl}
    {history : List (IssueAttempt F)} (h : IssueHistoryInv x s history)
    {messages : List F} {e : F} (hc : s.eCache messages = some e) :
    IssueHistoryInv x s (history ++ [⟨messages, if x + e = 0 then none else some e⟩]) := by
  intro a
  constructor
  · intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact (h a).mp hm
    · have ha := List.mem_singleton.mp hm
      subst a
      simp [hc]
  · intro hs
    exact List.mem_append_left _ ((h a).mpr hs)

private theorem issueHistory_new {x : F} {s s' : HState F Lbl}
    {history : List (IssueAttempt F)} (h : IssueHistoryInv x s history)
    {messages : List F} (hc : s.eCache messages = none) (e : F)
    (hc' : s'.eCache = Function.update s.eCache messages (some e)) :
    IssueHistoryInv x s' (history ++ [⟨messages, if x + e = 0 then none else some e⟩]) := by
  rintro ⟨ms, reply⟩
  rw [List.mem_append, List.mem_singleton, h, hc']
  by_cases hm : ms = messages
  · subst ms
    simp [hc, eq_comm]
  · simp [hm]

variable {G : Type} [AddCommGroup G] [Module F G] [DecidableEq Lbl] [SampleableType F]

private theorem honest_issueHistory_step (ip : IssuerParams F) (x : F) (n0 nh : ℕ)
    (genLbl : List Lbl) (g : G) (t : Fin (n0 + nh) → G) (r : EReq F Lbl)
    (s : (envH ip x n0 nh genLbl g t).σ) (history : List (IssueAttempt F))
    (h : IssueHistoryInv x s.1 history) (p)
    (hp : p ∈ support (((envH ip x n0 nh genLbl g t).step r).run s)) :
    IssueHistoryInv x p.2.1 (recordIssue history r p.1.1) := by
  rw [envH_run] at hp
  obtain ⟨z, hz, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  simp only [support_pure, Set.mem_singleton_iff] at hp
  subst hp
  cases r with
  | h2c _ =>
      simp only [hStep] at hz
      split at hz <;> simp only [support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;> exact h
  | issue messages =>
      cases hc : s.1.eCache messages with
      | none =>
          simp only [hStep, hc] at hz
          obtain ⟨e, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          by_cases he : x + e = 0
          · simp only [he, ite_true, support_pure, Set.mem_singleton_iff] at hz
            subst hz
            simpa [recordIssue, he] using issueHistory_new h hc e (s' :=
              { s.1 with eCache := Function.update s.1.eCache messages (some e) }) rfl
          · simp only [he, ite_false, support_pure, Set.mem_singleton_iff] at hz
            subst hz
            exact (by simpa [recordIssue, he] using issueHistory_new h hc e (s' :=
              { s.1 with eCache := Function.update s.1.eCache messages (some e)
                         count := s.1.count + 1
                         issued := s.1.issued ++ [(1 + n0 + s.1.count, e)] }) rfl)
      | some e =>
          simp only [hStep, hc, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact issueHistory_cached h hc
  | coins _ =>
      simp only [hStep] at hz
      obtain ⟨v, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact h

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type}
variable [DecidableEq H] [DecidableEq G]

omit [DecidableEq Lbl] in
/-- An issuance-history invariant that holds initially and is preserved by each observed
environment reply holds at the end of the prover and verifier run. -/
theorem algRunSt_issuanceHistory_inv (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (env : Env unifSpec G (EReq F Lbl) ERep) {Inp : Type}
    (P : AlgProver F G H (EReq F Lbl) ERep Inp Out) (inp : Inp) (gens : List G)
    (I : env.σ → List (IssueAttempt F) → Prop)
    (hinit : ∀ s ∈ support env.init, I s [])
    (hstep : ∀ (r : EReq F Lbl) (s : env.σ) (history : List (IssueAttempt F)), I s history →
      ∀ p ∈ support ((env.step r).run s), I p.2 (recordIssue history r p.1.1))
    (z : AlgResult A × (withIssuanceHistory env).σ)
    (hz : z ∈ support (algRunSt A (withIssuanceHistory env) P inp gens)) :
    I z.2.1 z.2.2 := by
  let logged := withIssuanceHistory env
  have preserve (q) (st : GState F G H logged.σ) (hs : I st.envState.1 st.envState.2)
      (p) (hp : p ∈ support ((handler A logged q).run st)) :
      I p.2.envState.1 p.2.envState.2 := by
    rcases q with ⟨⟨req, groups⟩, coeffs⟩
    cases req with
    | hash hh =>
        rw [handler_hash_run] at hp
        split at hp
        · simp only [support_pure, Set.mem_singleton_iff] at hp
          subst hp
          exact hs
        · obtain ⟨c, _, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
          simp only [support_pure, Set.mem_singleton_iff] at hp
          subst hp
          exact hs
    | env r =>
        rw [handler_env_run] at hp
        obtain ⟨res, hr, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
        simp only [support_pure, Set.mem_singleton_iff] at hp
        subst hp
        change res ∈ support ((env.step r).run st.envState.1 >>= fun p =>
          pure (p.1, p.2, recordIssue st.envState.2 r p.1.1)) at hr
        obtain ⟨prior, hprior, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
        simp only [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact hstep r _ _ hs prior hprior
  simp only [algRunSt] at hz
  obtain ⟨s₀, h₀, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨⟨out, st⟩, h₁, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨⟨ω, st'⟩, h₂, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  simp only [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have hi : I s₀.1 s₀.2 := by
    change s₀ ∈ support (env.init >>= fun s => pure (s, [])) at h₀
    obtain ⟨s, hs, h₀⟩ := (mem_support_bind_iff _ _ _).mp h₀
    simp only [support_pure, Set.mem_singleton_iff] at h₀
    subst h₀
    exact hinit s hs
  have hst := OracleComp.simulateQ_run_preserves_inv_of_query (handler A logged)
    (fun s => I s.envState.1 s.envState.2) preserve _ _ hi (out, st) h₁
  obtain ⟨-, he⟩ := loop_keep A m _ st ω st' h₂
  show I st'.envState.1 st'.envState.2
  rw [he]
  exact hst

/-- All observed attempts, including failed and repeated ones, agree with the original honest
signer's cache at the end of the run. -/
theorem honest_issueHistory (ip : IssuerParams F) (x : F) (n0 nh : ℕ)
    (genLbl : List Lbl) (g : G) (t : Fin (n0 + nh) → G)
    (A : AlgStarSetting F G m Stmt Proof Commit H Out) {Inp : Type}
    (P : AlgProver F G H (EReq F Lbl) ERep Inp Out) (inp : Inp) (gens : List G)
    (z : AlgResult A × LoggedAnnexState F Lbl n0 nh)
    (hz : z ∈ support (algRunSt A (withIssuanceHistory (envH ip x n0 nh genLbl g t))
      P inp gens)) : IssueHistoryInv x z.2.1.1 z.2.2 := by
  exact algRunSt_issuanceHistory_inv A (envH ip x n0 nh genLbl g t) P inp gens
    (fun s history => IssueHistoryInv x s.1 history)
    (fun s hs => by
      simp only [envH, support_pure, Set.mem_singleton_iff] at hs
      subst hs
      simp [IssueHistoryInv])
    (honest_issueHistory_step ip x n0 nh genLbl g t) z hz

omit [DecidableEq Lbl] [SampleableType F] in
/-- The successful log contains exactly the message and scalar pairs that the honest signer
successfully issued. Its list order and repetitions are given by `signedVectors_recordIssue`. -/
theorem successfulIssuances_iff_cache {x : F} {s : HState F Lbl}
    {history : List (IssueAttempt F)} (h : IssueHistoryInv x s history) (messages : List F) (e : F) :
    (messages, e) ∈ successfulIssuances history ↔ s.eCache messages = some e ∧ x + e ≠ 0 := by
  rw [mem_successfulIssuances, h]
  cases hc : s.eCache messages with
  | none => simp
  | some e' =>
      by_cases he : x + e' = 0
      · simp [he]
        intro heq
        subst e
        exact he
      · simp [he]
        intro heq
        subst e
        exact he


omit [DecidableEq Lbl] [SampleableType F] in
/-- A vector is in the successful-only log precisely when its cached scalar allowed issuance. -/
theorem signedVectors_iff_cache {x : F} {s : HState F Lbl} {history : List (IssueAttempt F)}
    (h : IssueHistoryInv x s history) (messages : List F) :
    messages ∈ signedVectors history ↔ ∃ e, s.eCache messages = some e ∧ x + e ≠ 0 := by
  simp only [signedVectors, List.mem_map]
  constructor
  · rintro ⟨⟨ms, e⟩, hmem, rfl⟩
    exact ⟨e, (successfulIssuances_iff_cache h ms e).mp hmem⟩
  · rintro ⟨e, he⟩
    exact ⟨(messages, e), (successfulIssuances_iff_cache h messages e).mpr he, rfl⟩

section Annex
variable {G2 GT CtxB CtxR : Type} {k : ℕ}
variable [AddCommGroup G2] [Module F G2] [AddCommGroup GT] [Module F GT]
variable [DecidableEq GT] [DecidableEq CtxB] [DecidableEq CtxR]

/-- At fixed key and generators, projecting out the audit trail gives the original AGM run. -/
theorem loggedAnnexRun_erase (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
    (ip : IssuerParams F) (n0 nh : ℕ) (genLbl : List Lbl)
    (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out)
    (inp : G2 → Inp) (g : G) (x : F) (t : Fin (n0 + nh) → G) :
    (fun z => (z.1, z.2.1.2)) <$> loggedAnnexRun pair bp2 ip n0 nh genLbl ao P inp g x t =
      relRun (annexAt pair bp2 (x • bp2) ao) (honestEnv ip x n0 nh genLbl)
        P (inp (x • bp2)) g t := by
  let A := annexAt pair bp2 (x • bp2) ao
  let env := envH ip x n0 nh genLbl g t
  let X := honestEnv (G := G) ip x n0 nh genLbl
  let gens := (X.gens g t).map Prod.fst
  have he := algRunSt_eraseIssuanceHistory env A _ rfl P (inp (x • bp2)) gens
  have ht : algRunSt A (X.track g t) P (inp (x • bp2)) gens =
      algRunSt A env P (inp (x • bp2)) gens :=
    (id_map _).symm.trans (track_run_eq ip x n0 nh genLbl g t A P (inp (x • bp2)) gens)
  have hm := congrArg (fun r : ProbComp (AlgResult A × env.σ) => (fun z => (z.1, z.2.2)) <$> r)
    (he.trans ht.symm)
  simp only [Functor.map_map] at hm
  exact hm.trans (map_eq_bind_pure_comp ProbComp (fun z : AlgResult A × env.σ => (z.1, z.2.2))
    (algRunSt A (X.track g t) P (inp (x • bp2)) gens))

/-- At every output in the support of the annex game, the vector log is exactly the projection
of all successful issuance replies. The companion step theorem accounts for order and multiplicity. -/
theorem annexIssuanceGame_signedVectors (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
    (ip : IssuerParams F) (n0 nh : ℕ) (genLbl : List Lbl)
    (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out)
    (inp : G2 → Inp) (g : G) (z)
    (hz : z ∈ support (annexIssuanceGame pair bp2 ip n0 nh genLbl ao P inp g))
    (messages : List F) :
    messages ∈ signedVectors z.2.2.2.2 ↔
      ∃ e, z.2.2.2.1.1.eCache messages = some e ∧ z.1 + e ≠ 0 := by
  simp only [annexIssuanceGame] at hz
  obtain ⟨x, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨run, hrun, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  simp only [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact signedVectors_iff_cache
    (honest_issueHistory ip x n0 nh genLbl g (fun i => y i • g) _ P _ _ run hrun) messages

end Annex

end Agm.Bbs
