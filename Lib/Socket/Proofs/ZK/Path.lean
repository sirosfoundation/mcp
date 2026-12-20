-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZK.Entry

/-!
# P2.15 (S3′) The worst number of oracle queries of a real prover

`worstQ n`: `n` when an abort is possible, else `min n 1`. The real prover with `n` attempts makes
at most `worstQ n` queries (`isQueryBoundP_fsRun_worst`), and some run makes that many
(`fsRun_path`): a query bound on a program that starts with the prover leaves at most the bound
minus `worstQ n` for the rest. Over the proofs run in order (`seqDep_path`), the sum of the
`worstQ` is at most the bound.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type}

theorem isQueryBoundP_liftComp_bind {α γ : Type} (oa : ProbComp α)
    (f : α → OracleComp (unifSpec + (H →ₒ Chal)) γ) (N : ℕ)
    (h : IsQueryBoundP (liftComp oa (unifSpec + (H →ₒ Chal)) >>= f) (· matches .inr _) N) :
    ∀ x ∈ support oa, IsQueryBoundP (f x) (· matches .inr _) N := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro x hx
    simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx
    simpa using h
  | query_bind t g ih =>
    intro x hx
    simp only [liftComp_bind, liftComp_query, bind_assoc] at h
    change IsQueryBoundP (liftM ((unifSpec + (H →ₒ Chal)).query (.inl t)) >>= _) _ N at h
    rw [isQueryBoundP_query_bind_iff] at h
    rw [mem_support_bind_iff] at hx
    obtain ⟨u, -, hx⟩ := hx
    exact ih u (by simpa using h.2 u) x hx

variable [DecidableEq H] [SampleableType Chal]
variable {Stmt Wit Commit St Resp Proof : Type} {relB : Stmt → Wit → Bool}
  (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB) (hashIn : Stmt → Commit → H)
  (s : Stmt) (w : Wit)

open Classical in
/-- The worst number of oracle queries of the real prover with `n` attempts. -/
noncomputable def worstQ (n : ℕ) : ℕ := if CanAbort ep s w then n else min n 1

omit [DecidableEq H] [SampleableType Chal] in
theorem worstQ_pos (hA : CanAbort ep s w) (n : ℕ) : worstQ ep s w n = n := by
  simp [worstQ, hA]

omit [DecidableEq H] [SampleableType Chal] in
theorem worstQ_neg (hA : ¬ CanAbort ep s w) (n : ℕ) : worstQ ep s w n = min n 1 := by
  simp [worstQ, hA]

omit [DecidableEq H] [SampleableType Chal] in
theorem fsRun_bind_succ {γ : Type} (n : ℕ)
    (f : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) γ) :
    ep.fsRun hashIn s w (n + 1) >>= f =
      liftComp (ep.ids.commit s w) (unifSpec + (H →ₒ Chal)) >>= fun x =>
        (liftM ((unifSpec + (H →ₒ Chal)).query (.inr (hashIn s x.1))) :
          OracleComp (unifSpec + (H →ₒ Chal)) Chal) >>= fun c =>
        liftComp (ep.ids.respond s w x.2 c) (unifSpec + (H →ₒ Chal)) >>= fun oz =>
          match oz with
          | some z => f (some (ep.toProof x.1 c z))
          | none => ep.fsRun hashIn s w n >>= f := by
  simp only [EntryProver.fsRun, bind_assoc]
  refine bind_congr fun x => bind_congr fun c => bind_congr fun oz => ?_
  cases oz <;> simp

omit [DecidableEq H] in
/-- Some run of the real prover makes `worstQ n` queries. -/
theorem fsRun_path {γ : Type} (f : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) γ) :
    ∀ (n N : ℕ), IsQueryBoundP (ep.fsRun hashIn s w n >>= f) (· matches .inr _) N →
      worstQ ep s w n ≤ N ∧ ∃ r, IsQueryBoundP (f r) (· matches .inr _) (N - worstQ ep s w n) := by
  intro n
  by_cases hA : CanAbort ep s w
  · have hw := worstQ_pos ep s w hA
    obtain ⟨x, hx, c, hc⟩ := hA
    induction n with
    | zero => intro N h; exact ⟨by simp [hw], none, by simpa [hw, EntryProver.fsRun] using h⟩
    | succ n ih =>
      intro N h
      rw [fsRun_bind_succ] at h
      have h1 := isQueryBoundP_liftComp_bind _ _ N h x hx
      rw [isQueryBoundP_query_bind_iff] at h1
      have h2 := isQueryBoundP_liftComp_bind _ _ _ (h1.2 c) none hc
      simp only [↓reduceIte] at h2
      obtain ⟨h3, r, hr⟩ := ih (N - 1) h2
      have h0 : 0 < N := h1.1.resolve_left (by simp)
      rw [hw] at h3 hr ⊢
      exact ⟨by omega, r, by rwa [show N - (n + 1) = N - 1 - n by omega]⟩
  · cases n with
    | zero =>
      intro N h
      rw [worstQ_neg ep s w hA]
      exact ⟨by simp, none, by simpa [EntryProver.fsRun] using h⟩
    | succ n =>
      intro N h
      have hw : worstQ ep s w (n + 1) = 1 := by rw [worstQ_neg ep s w hA]; omega
      rw [fsRun_bind_succ] at h
      obtain ⟨x, hx⟩ := support_nonempty (ep.ids.commit s w)
      obtain ⟨c, -⟩ := support_nonempty ($ᵗ Chal)
      have h1 := isQueryBoundP_liftComp_bind _ _ N h x hx
      rw [isQueryBoundP_query_bind_iff] at h1
      obtain ⟨oz, hoz⟩ := support_nonempty (ep.ids.respond s w x.2 c)
      have h2 := isQueryBoundP_liftComp_bind _ _ _ (h1.2 c) oz hoz
      have h0 : 0 < N := h1.1.resolve_left (by simp)
      cases oz with
      | none => exact absurd ⟨x, hx, c, hoz⟩ hA
      | some z => exact ⟨by omega, _, by simpa [hw] using h2⟩

omit [DecidableEq H] [SampleableType Chal] in
/-- **The real prover makes at most `worstQ n` queries.** -/
theorem isQueryBoundP_fsRun_worst (n : ℕ) :
    IsQueryBoundP (ep.fsRun hashIn s w n) (· matches .inr _) (worstQ ep s w n) := by
  by_cases hA : CanAbort ep s w
  · rw [worstQ_pos ep s w hA]
    exact isQueryBoundP_fsRun ep hashIn s w n
  · rw [worstQ_neg ep s w hA]
    cases n with
    | zero => simp [EntryProver.fsRun]
    | succ n =>
      rw [show min (n + 1) 1 = 0 + 1 by omega, ← bind_pure (ep.fsRun hashIn s w (n + 1)),
        fsRun_bind_succ]
      refine isQueryBoundP_bind (isQueryBoundP_liftComp_zero _) fun x hx => ?_
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inr (by omega), fun c => ?_⟩
      rw [show (if (Sum.inr (hashIn s x.1) : ℕ ⊕ H) matches .inr _ then 0 + 1 - 1 else 0 + 1) =
        0 + 0 by simp]
      refine isQueryBoundP_bind (isQueryBoundP_liftComp_zero _) fun oz hoz => ?_
      cases oz with
      | none => exact absurd ⟨x, by rwa [support_liftComp] at hx, c, by rwa [support_liftComp] at hoz⟩ hA
      | some z => simp

omit [DecidableEq H] [SampleableType Chal] in
/-- **Over proofs run in order**, the sums of their path bounds are at most the bound. -/
theorem seqDep_path : ∀ {n : ℕ} {β : Fin n → Type}
    (g : (i : Fin n) → OracleComp (unifSpec + (H →ₒ Chal)) (β i)) (wq : Fin n → ℕ),
    (∀ i {γ : Type} (f : β i → OracleComp (unifSpec + (H →ₒ Chal)) γ) (N : ℕ),
      IsQueryBoundP (g i >>= f) (· matches .inr _) N →
        wq i ≤ N ∧ ∃ r, IsQueryBoundP (f r) (· matches .inr _) (N - wq i)) →
    ∀ {γ : Type} (f : ((i : Fin n) → β i) → OracleComp (unifSpec + (H →ₒ Chal)) γ) (N : ℕ),
      IsQueryBoundP (seqDep g >>= f) (· matches .inr _) N → ∑ i, wq i ≤ N
  | 0, _, _, _, _, _, _, _, _ => by simp
  | n + 1, β, g, wq, hg, γ, f, N, h => by
      rw [Fin.sum_univ_succ]
      simp only [seqDep, bind_assoc, pure_bind] at h
      obtain ⟨h0, a, ha⟩ := hg 0 _ N h
      have := seqDep_path (β := fun i => β i.succ) (fun i => g i.succ) (fun i => wq i.succ)
        (fun i => hg i.succ) _ _ ha
      omega

end Socket
