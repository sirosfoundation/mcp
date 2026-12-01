-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree.StatRounds

/-!
# P3.6 `privOfChallengeTree`, the statistical half: fresh rounds draw the challenges first

**`adapt_fresh_eq`**: the rounds with fresh uniform challenges recorded in the cache
(`freshSrc`) have the distribution of drawing a uniform challenge vector `c` first, running the
rounds at fixed challenges `c` (`fixRounds`), and recording every round's input with its challenge
(`updAll`). A uniform vector over `Fin (n + 1)` is a uniform first coordinate and an independent
uniform tail (`uniform_cons_eq`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- The cache after recording every round's input with its challenge, in order. -/
def updAll : ∀ {n : ℕ} {β : Fin n → Type}, ((r : Fin n) → β r → H) → Cache H Chal →
    ((r : Fin n) → β r) → (Fin n → Chal) → Cache H Chal
  | 0, _, _, σ, _, _ => σ
  | _ + 1, β, hin, σ, xs, c => updAll (β := fun r => β r.succ) (fun r => hin r.succ)
      (Function.update σ (hin 0 (xs 0)) (some (c 0))) (fun r => xs r.succ) (fun r => c r.succ)

omit [DecidableEq H] in
/-- A uniform vector is a uniform first coordinate and an independent uniform tail. -/
theorem uniform_cons_eq (n : ℕ) :
    ($ᵗ (Fin (n + 1) → Chal) : ProbComp (Fin (n + 1) → Chal)) =ᵈ
      (($ᵗ Chal) >>= fun c₀ => ($ᵗ (Fin n → Chal)) >>= fun ct =>
        pure (Fin.cons c₀ ct : Fin (n + 1) → Chal)) := by
  refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
  have h := SampleableType.prEvent_uniformSample_pair_of_bijective
    (α := Chal) (β := Fin n → Chal) (γ := Fin (n + 1) → Chal)
    (g := fun c₀ ct => (Fin.cons c₀ ct : Fin (n + 1) → Chal))
    (Fin.consEquiv (fun _ : Fin (n + 1) => Chal)).bijective p
  rw [← h]
  simp only [prEvent_norm, map_bind]

/-- **Fresh rounds draw the challenges first.** -/
theorem adapt_fresh_eq {S : Type} : ∀ {n : ℕ} {β : Fin n → Type}
    (msg : (r : Fin n) → S → ProbComp (β r × S)) (recv : (r : Fin n) → S → Chal → S)
    (hin : (r : Fin n) → β r → H) (st : S) (σ : Cache H Chal),
    (adaptRounds msg recv (freshSrc hin)).run (st, σ) =ᵈ
      (($ᵗ (Fin n → Chal)) >>= fun c =>
        (fun p => ((fun r => (p.1 r, c r)), (p.2, updAll hin σ p.1 c))) <$>
          (fixRounds msg recv c).run st)
  | 0, β, msg, recv, hin, st, σ => by
      simp only [adaptRounds, fixRounds, seqDep, StateT.run_pure, map_pure, updAll]
      have e : ∀ c : Fin 0 → Chal,
          ((fun r => ((fun i => Fin.elim0 i : (r : Fin 0) → β r) r, c r)) :
            (r : Fin 0) → β r × Chal) = fun i => Fin.elim0 i :=
        fun c => funext fun i => i.elim0
      simp only [e]
      exact (EvalDistEq.bind_const _ _).symm
  | n + 1, β, msg, recv, hin, st, σ => by
      rw [adaptRounds_succ]
      simp only [freshSrc, bind_assoc, pure_bind]
      have ih := fun st' σ' => adapt_fresh_eq (β := fun r => β r.succ) (fun r => msg r.succ)
        (fun r => recv r.succ) (fun r => hin r.succ) st' σ'
      -- the tail by the induction hypothesis
      refine (EvalDistEq.bind_right _ fun (xs : β 0 × S) => EvalDistEq.bind_right _
        fun (c₀ : Chal) => EvalDistEq.bind_left (ih (recv 0 xs.2 c₀)
          (Function.update σ (hin 0 xs.1) (some c₀))) _).trans ?_
      -- the vector as its first coordinate and its tail, the prover's message first
      refine EvalDistEq.trans ?_ (EvalDistEq.bind_left (uniform_cons_eq n) _).symm
      simp only [bind_assoc, pure_bind, map_bind, fixRounds_succ, Fin.cons_zero, Fin.cons_succ]
      refine EvalDistEq.trans ?_ (EvalDistEq.bind_right _ fun c₀ =>
        (EvalDistEq.bind_bind_swap _ _ _).symm)
      refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _).symm
      refine EvalDistEq.bind_right _ fun xs => EvalDistEq.bind_right _ fun c₀ =>
        EvalDistEq.bind_right _ fun ct => ?_
      simp only [bind_map_left, map_pure]
      refine EvalDistEq.bind_right _ fun p => ?_
      have e1 : (Fin.cons (α := fun r => β r × Chal) (xs.1, c₀) fun r => (p.1 r, ct r)) =
          fun r => ((Fin.cons (α := β) xs.1 p.1 : (r : Fin (n + 1)) → β r) r,
            (Fin.cons c₀ ct : Fin (n + 1) → Chal) r) := by
        funext r
        refine Fin.cases ?_ (fun i => ?_) r <;> simp
      simp only [e1, updAll, Fin.cons_zero, Fin.cons_succ]
      rfl

end Socket
