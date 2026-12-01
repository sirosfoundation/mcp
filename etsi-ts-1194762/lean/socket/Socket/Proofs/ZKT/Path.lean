-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZKT.PathRounds

/-!
# P3.17 (S3′_T) The worst number of oracle queries of a `μ`-round prover

`worstQT n`: `n·μ` when an abort is possible, else `min n 1·μ`. The real prover with `n` attempts
makes at most `worstQT n` queries (`isQueryBoundP_fsRun_worstT`), and some run makes that many
(`fsRun_pathT`): a query bound on a program that starts with the prover leaves at most the bound
minus `worstQT n` for the rest (as `fsRun_path`; an attempt is a run at fixed challenges,
`ocRounds_path`, `ocRounds_support`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]
variable {μ : ℕ} {Stmt Wit Resp Proof : Type} {Pre : Fin μ → Type}
  (rp : RoundProver μ Stmt Wit Pre Chal Resp Proof) (hin : (r : Fin μ) → Stmt → Pre r → H)
  (s : Stmt) (w : Wit)

open Classical in
/-- The worst number of oracle queries of the real prover with `n` attempts. -/
noncomputable def worstQT (n : ℕ) : ℕ := if CanAbortT rp s w then n * μ else min n 1 * μ

omit [DecidableEq H] [SampleableType Chal] in
theorem attemptAt_eq (c : Fin μ → Chal) :
    rp.attemptAt s w c = rp.init s w >>= fun st =>
      (fixRounds (fun r => rp.msg r s w) rp.recv c).run st >>= fun p =>
        rp.resp s w p.2 >>= fun oz => pure (p.1, oz) := by
  simp only [RoundProver.attemptAt, fixRounds]

omit [DecidableEq H] [SampleableType Chal] in
/-- An abort on some path makes an abort possible. -/
theorem canAbortT_of (c : Fin μ → Chal) (st : rp.St) (hst : st ∈ support (rp.init s w))
    (p : ((r : Fin μ) → Pre r) × rp.St)
    (hp : p ∈ support ((fixRounds (fun r => rp.msg r s w) rp.recv c).run st))
    (hn : none ∈ support (rp.resp s w p.2)) : CanAbortT rp s w := by
  refine ⟨c, (p.1, none), ?_, rfl⟩
  rw [attemptAt_eq]
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
  exact ⟨st, hst, p, hp, none, hn, rfl⟩

omit [DecidableEq H] [SampleableType Chal] in
theorem fsRun_bind_succT {γ : Type} (n : ℕ)
    (f : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) γ) :
    rp.fsRun hin s w (n + 1) >>= f =
      liftComp (rp.init s w) (unifSpec + (H →ₒ Chal)) >>= fun st =>
        (ocRounds (fun r => rp.msg r s w) rp.recv (fun r => hin r s)).run st >>= fun p =>
          liftComp (rp.resp s w p.2) (unifSpec + (H →ₒ Chal)) >>= fun oz =>
            match oz with
            | some z => f (some (rp.toProof p.1 z))
            | none => rp.fsRun hin s w n >>= f := by
  simp only [RoundProver.fsRun, bind_assoc]
  refine bind_congr fun st => ?_
  rw [show rp.fsRounds hin s w = ocRounds (fun r => rp.msg r s w) rp.recv (fun r => hin r s)
    from rfl]
  refine bind_congr fun p => ?_
  obtain ⟨tr, st'⟩ := p
  refine bind_congr fun oz => ?_
  cases oz <;> simp

omit [DecidableEq H] in
/-- **Some run of the real prover makes `worstQT n` queries.** -/
theorem fsRun_pathT {γ : Type} (f : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) γ) :
    ∀ (n N : ℕ), IsQueryBoundP (rp.fsRun hin s w n >>= f) (· matches .inr _) N →
      worstQT rp s w n ≤ N ∧
        ∃ r, IsQueryBoundP (f r) (· matches .inr _) (N - worstQT rp s w n) := by
  classical
  intro n
  by_cases hA : CanAbortT rp s w
  · have hw : ∀ n, worstQT rp s w n = n * μ := fun n => by simp [worstQT, hA]
    obtain ⟨c, a, ha, hnone⟩ := hA
    rw [attemptAt_eq] at ha
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ha
    obtain ⟨st, hst, p, hp, oz, hoz, rfl⟩ := ha
    simp only at hnone
    subst hnone
    induction n with
    | zero => intro N h; exact ⟨by simp [hw], none, by simpa [hw, RoundProver.fsRun] using h⟩
    | succ n ih =>
      intro N h
      rw [fsRun_bind_succT] at h
      have h1 := isQueryBoundP_liftComp_bind _ _ N h st hst
      obtain ⟨h2, h3⟩ := ocRounds_path _ _ _ c st p hp _ N h1
      have h4 := isQueryBoundP_liftComp_bind _ _ _ h3 none hoz
      obtain ⟨h5, r, hr⟩ := ih (N - μ) h4
      rw [hw] at h5 hr ⊢
      refine ⟨by rw [Nat.add_mul, one_mul]; omega, r, ?_⟩
      rwa [show N - (n + 1) * μ = N - μ - n * μ by rw [Nat.add_mul, one_mul]; omega]
  · have hw : ∀ n, worstQT rp s w n = min n 1 * μ := fun n => by simp [worstQT, hA]
    cases n with
    | zero =>
      intro N h
      exact ⟨by simp [hw], none, by simpa [hw, RoundProver.fsRun] using h⟩
    | succ n =>
      intro N h
      have hw1 : worstQT rp s w (n + 1) = μ := by rw [hw]; simp
      rw [hw1]
      rw [fsRun_bind_succT] at h
      obtain ⟨c, -⟩ := support_nonempty ($ᵗ (Fin μ → Chal))
      obtain ⟨st, hst⟩ := support_nonempty (rp.init s w)
      obtain ⟨p, hp⟩ := support_nonempty ((fixRounds (fun r => rp.msg r s w) rp.recv c).run st)
      obtain ⟨oz, hoz⟩ := support_nonempty (rp.resp s w p.2)
      have h1 := isQueryBoundP_liftComp_bind _ _ N h st hst
      obtain ⟨h2, h3⟩ := ocRounds_path _ _ _ c st p hp _ N h1
      have h4 := isQueryBoundP_liftComp_bind _ _ _ h3 oz hoz
      cases oz with
      | none => exact absurd (canAbortT_of rp s w c st hst p hp hoz) hA
      | some z => exact ⟨h2, _, h4⟩

omit [SampleableType Chal] in
/-- **The real prover makes at most `worstQT n` queries.** -/
theorem isQueryBoundP_fsRun_worstT (n : ℕ) :
    IsQueryBoundP (rp.fsRun hin s w n) (· matches .inr _) (worstQT rp s w n) := by
  classical
  by_cases hA : CanAbortT rp s w
  · rw [show worstQT rp s w n = n * μ by simp [worstQT, hA]]
    exact isQueryBoundP_fsRunT rp hin s w n
  · rw [show worstQT rp s w n = min n 1 * μ by simp [worstQT, hA]]
    cases n with
    | zero => simp [RoundProver.fsRun]
    | succ n =>
      rw [show min (n + 1) 1 * μ = 0 + (μ + 0) by simp, ← bind_pure (rp.fsRun hin s w (n + 1)),
        fsRun_bind_succT]
      refine isQueryBoundP_bind (isQueryBoundP_liftComp_zero _) fun st hst => ?_
      refine isQueryBoundP_bind ((isQueryBoundP_fsRounds rp hin s w st :)) fun p hp => ?_
      rw [← zero_add 0]
      refine isQueryBoundP_bind (isQueryBoundP_liftComp_zero _) fun oz hoz => ?_
      cases oz with
      | some z => simp
      | none =>
        rw [support_liftComp] at hst hoz
        exact absurd (canAbortT_of rp s w _ st hst _
          (ocRounds_support _ _ _ st p hp) hoz) hA

end Socket
