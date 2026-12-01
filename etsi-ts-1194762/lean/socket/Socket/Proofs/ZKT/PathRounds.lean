-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZKT.EntryTV
import Socket.Proofs.ZK.Path

/-!
# P3.16 (S3′_T) Paths through the rounds against the oracle

`ocRounds`: rounds against the random oracle (round `r` queries `hinr r x` for its message `x`),
the form of `fsRounds` (`fsRounds_eq`).
* `ocRounds_path`: for any run of the rounds at fixed challenges `c`, a query bound on the rounds
  followed by a continuation `k` leaves at most the bound minus `n` for `k` at that transcript
  (the oracle may answer `c`);
* `ocRounds_support`: every run against the oracle is a run at its own challenges.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type}

/-- Rounds against the random oracle. -/
def ocRounds {S : Type} {n : ℕ} {β : Fin n → Type} (msg : (r : Fin n) → S → ProbComp (β r × S))
    (recv : (r : Fin n) → S → Chal → S) (hinr : (r : Fin n) → β r → H) :
    StateT S (OracleComp (unifSpec + (H →ₒ Chal))) ((r : Fin n) → β r × Chal) :=
  seqDep (β := fun r => β r × Chal) fun r => StateT.mk fun st => do
    let xs ← liftComp (msg r st) (unifSpec + (H →ₒ Chal))
    let c ← liftM ((unifSpec + (H →ₒ Chal)).query (.inr (hinr r xs.1)))
    pure ((xs.1, c), recv r xs.2 c)

theorem ocRounds_succ {S : Type} {n : ℕ} {β : Fin (n + 1) → Type}
    (msg : (r : Fin (n + 1)) → S → ProbComp (β r × S)) (recv : (r : Fin (n + 1)) → S → Chal → S)
    (hinr : (r : Fin (n + 1)) → β r → H) (st : S) :
    (ocRounds msg recv hinr).run st =
      liftComp (msg 0 st) (unifSpec + (H →ₒ Chal)) >>= fun xs =>
        (liftM ((unifSpec + (H →ₒ Chal)).query (.inr (hinr 0 xs.1))) :
          OracleComp (unifSpec + (H →ₒ Chal)) Chal) >>= fun c =>
        (ocRounds (β := fun r => β r.succ) (fun r => msg r.succ) (fun r => recv r.succ)
          (fun r => hinr r.succ)).run (recv 0 xs.2 c) >>= fun p =>
            pure (Fin.cons (α := fun r => β r × Chal) (xs.1, c) p.1, p.2) := by
  simp only [ocRounds, seqDep, StateT.run_bind, StateT.run_mk, StateT.run_pure, bind_assoc,
    pure_bind]
  rfl

/-- **A path through the rounds at fixed challenges.** -/
theorem ocRounds_path {S γ : Type} : ∀ {n : ℕ} {β : Fin n → Type}
    (msg : (r : Fin n) → S → ProbComp (β r × S)) (recv : (r : Fin n) → S → Chal → S)
    (hinr : (r : Fin n) → β r → H) (c : Fin n → Chal) (st : S) (p : ((r : Fin n) → β r) × S),
    p ∈ support ((fixRounds msg recv c).run st) →
    ∀ (k : ((r : Fin n) → β r × Chal) × S → OracleComp (unifSpec + (H →ₒ Chal)) γ) (N : ℕ),
      IsQueryBoundP ((ocRounds msg recv hinr).run st >>= k) (· matches .inr _) N →
      n ≤ N ∧ IsQueryBoundP (k ((fun r => (p.1 r, c r)), p.2)) (· matches .inr _) (N - n)
  | 0, β, msg, recv, hinr, c, st, p, hp, k, N, h => by
      simp only [fixRounds, seqDep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      simp only [ocRounds, seqDep, StateT.run_pure, pure_bind] at h
      refine ⟨Nat.zero_le _, ?_⟩
      have e : ((fun r => ((fun i => Fin.elim0 i : (r : Fin 0) → β r) r, c r)) :
          (r : Fin 0) → β r × Chal) = fun i => Fin.elim0 i := funext fun i => i.elim0
      simpa [e] using h
  | n + 1, β, msg, recv, hinr, c, st, p, hp, k, N, h => by
      rw [fixRounds_succ] at hp
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨xs, hxs, p', hp', rfl⟩ := hp
      rw [ocRounds_succ] at h
      simp only [bind_assoc, pure_bind] at h
      have h1 := isQueryBoundP_liftComp_bind _ _ N h xs hxs
      rw [isQueryBoundP_query_bind_iff] at h1
      have h0 : 0 < N := h1.1.resolve_left (by simp)
      have h2 := h1.2 (c 0)
      simp only [↓reduceIte] at h2
      obtain ⟨h3, h4⟩ := ocRounds_path (β := fun r => β r.succ) (fun r => msg r.succ)
        (fun r => recv r.succ) (fun r => hinr r.succ) (fun r => c r.succ) _ p' hp' _ (N - 1) h2
      refine ⟨by omega, ?_⟩
      have e : (Fin.cons (α := fun r => β r × Chal) (xs.1, c 0) fun r => (p'.1 r, c r.succ)) =
          fun r => ((Fin.cons (α := β) xs.1 p'.1 : (r : Fin (n + 1)) → β r) r, c r) := by
        funext r
        refine Fin.cases ?_ (fun i => ?_) r <;> simp
      rw [show N - (n + 1) = N - 1 - n by omega, ← e]
      exact h4

/-- **Every run against the oracle is a run at its own challenges.** -/
theorem ocRounds_support {S : Type} : ∀ {n : ℕ} {β : Fin n → Type}
    (msg : (r : Fin n) → S → ProbComp (β r × S)) (recv : (r : Fin n) → S → Chal → S)
    (hinr : (r : Fin n) → β r → H) (st : S) (p : ((r : Fin n) → β r × Chal) × S),
    p ∈ support ((ocRounds msg recv hinr).run st) →
    ((fun r => (p.1 r).1), p.2) ∈ support ((fixRounds msg recv (fun r => (p.1 r).2)).run st)
  | 0, β, msg, recv, hinr, st, p, hp => by
      simp only [ocRounds, seqDep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      simp only [fixRounds, seqDep, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq, and_true]
      funext i
      exact i.elim0
  | n + 1, β, msg, recv, hinr, st, p, hp => by
      rw [ocRounds_succ] at hp
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, support_liftComp]
        at hp
      obtain ⟨xs, hxs, c, -, p', hp', rfl⟩ := hp
      have ih := ocRounds_support (β := fun r => β r.succ) (fun r => msg r.succ)
        (fun r => recv r.succ) (fun r => hinr r.succ) _ p' hp'
      rw [fixRounds_succ]
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
      refine ⟨xs, hxs, _, ih, ?_⟩
      simp only [Prod.mk.injEq, and_true]
      funext r
      refine Fin.cases ?_ (fun i => ?_) r <;> simp

end Socket
