-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree.PrivPerfect
import Socket.Proofs.Priv.Attempt

/-!
# P3.5 `privOfChallengeTree`, the statistical half: rounds against a cache

`n` rounds of a prover (`adaptRounds`) whose challenges come from the lazily sampled oracle at the
rounds' hash inputs `hin r x` (`roSrc`), against the same rounds with fresh uniform challenges
recorded in the cache (`freshSrc`). With **jointly injective** round inputs (distinct rounds never
share a hash input), **`adapt_ro_fresh_eq`**: on every outcome whose round inputs were all
uncached at the start, the two have the same probability. (A round's input is then uncached when
it is asked: the earlier rounds recorded other points.)
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- The lazily sampled oracle at the round's hash input. -/
def roSrc {n : ℕ} {β : Fin n → Type} (hin : (r : Fin n) → β r → H) :
    (r : Fin n) → β r → Cache H Chal → ProbComp (Chal × Cache H Chal) :=
  fun r x σ => (roStep (hin r x)).run σ

/-- A fresh uniform challenge, recorded at the round's hash input. -/
def freshSrc {n : ℕ} {β : Fin n → Type} (hin : (r : Fin n) → β r → H) :
    (r : Fin n) → β r → Cache H Chal → ProbComp (Chal × Cache H Chal) :=
  fun r x σ => ($ᵗ Chal) >>= fun c => pure (c, Function.update σ (hin r x) (some c))

omit [DecidableEq H] [SampleableType Chal] in
/-- Point masses after a common draw, compared on its support. -/
theorem prEvent_bind_congr_supp {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β) (t : β)
    (h : ∀ x ∈ support mx, Pr{let y ← f x}[y = t] = Pr{let y ← g x}[y = t]) :
    Pr{let y ← mx >>= f}[y = t] = Pr{let y ← mx >>= g}[y = t] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ support mx
  · rw [h x hx]
  · have h0 : Pr{let z ← mx}[z = x] = 0 :=
      (prEvent_eq_zero_iff _ _).2 fun z hz hzx => hx (hzx ▸ hz)
    rw [h0, zero_mul, zero_mul]

omit [DecidableEq H] [SampleableType Chal] in
open Classical in
/-- The point mass of a run with a first round prepended. -/
theorem prEvent_cons_eq {n : ℕ} {β : Fin (n + 1) → Type} {S' : Type}
    (m : ProbComp (((r : Fin n) → β r.succ × Chal) × S')) (a : β 0 × Chal)
    (z : ((r : Fin (n + 1)) → β r × Chal) × S') :
    Pr{let y ← m >>= fun p => pure (Fin.cons (α := fun r => β r × Chal) a p.1, p.2)}[y = z] =
      if a = z.1 0 then Pr{let y ← m}[y = (fun r : Fin n => z.1 r.succ, z.2)] else 0 := by
  rw [show (m >>= fun p => pure (Fin.cons (α := fun r => β r × Chal) a p.1, p.2)) =
    (fun p => (Fin.cons (α := fun r => β r × Chal) a p.1, p.2)) <$> m from
    (map_eq_bind_pure_comp ProbComp _ m).symm, prEvent_map]
  split_ifs with ha
  · refine prEvent_congr _ _ _ fun y => ?_
    obtain ⟨zt, zs⟩ := z
    obtain ⟨yt, ys⟩ := y
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, rfl⟩
      refine ⟨funext fun r => ?_, rfl⟩
      rw [← h1]
      rfl
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      rw [ha]
      exact Fin.cons_self_tail zt
  · refine prEvent_eq_zero_of_forall_not _ _ fun y hy => ha ?_
    have h0 := congrArg (fun p => p.1 0) hy
    simpa using h0

omit [DecidableEq H] [SampleableType Chal] in
theorem injective_succ_round {n : ℕ} {β : Fin (n + 1) → Type} {hin : (r : Fin (n + 1)) → β r → H}
    (hinj : Function.Injective (fun p : (r : Fin (n + 1)) × β r => hin p.1 p.2)) :
    Function.Injective (fun p : (r : Fin n) × β r.succ => hin p.1.succ p.2) := by
  rintro ⟨r, x⟩ ⟨r', x'⟩ h
  have := hinj (a₁ := ⟨r.succ, x⟩) (a₂ := ⟨r'.succ, x'⟩) h
  simp only [Sigma.mk.injEq, Fin.succ_inj] at this
  obtain ⟨rfl, hx⟩ := this
  simp only [heq_eq_eq] at hx
  rw [hx]

/-- **The lazily sampled oracle and fresh challenges agree on outcomes with uncached inputs.** -/
theorem adapt_ro_fresh_eq {S : Type} : ∀ {n : ℕ} {β : Fin n → Type}
    (msg : (r : Fin n) → S → ProbComp (β r × S)) (recv : (r : Fin n) → S → Chal → S)
    (hin : (r : Fin n) → β r → H)
    (hinj : Function.Injective (fun p : (r : Fin n) × β r => hin p.1 p.2))
    (st : S) (σ : Cache H Chal) (z : ((r : Fin n) → β r × Chal) × (S × Cache H Chal)),
    (∀ r, σ (hin r (z.1 r).1) = none) →
    Pr{let y ← (adaptRounds msg recv (roSrc hin)).run (st, σ)}[y = z] =
      Pr{let y ← (adaptRounds msg recv (freshSrc hin)).run (st, σ)}[y = z]
  | 0, β, msg, recv, hin, _hinj, st, σ, z, _ => rfl
  | n + 1, β, msg, recv, hin, hinj, st, σ, z, hz => by
      classical
      rw [adaptRounds_succ, adaptRounds_succ]
      refine prEvent_bind_congr_eq _ _ _ _ fun xs => ?_
      by_cases hx : xs.1 = (z.1 0).1
      · have hfresh : σ (hin 0 xs.1) = none := hx ▸ hz 0
        have e : roSrc hin 0 xs.1 σ = freshSrc hin 0 xs.1 σ := by
          rw [roSrc, roStep_run_fresh _ _ hfresh, freshSrc, map_eq_bind_pure_comp]
          rfl
        rw [e]
        refine prEvent_bind_congr_supp _ _ _ _ fun ce hce => ?_
        have hce2 : ce.2 = Function.update σ (hin 0 xs.1) (some ce.1) := by
          simp only [freshSrc, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hce
          obtain ⟨c, -, rfl⟩ := hce
          rfl
        rw [prEvent_cons_eq, prEvent_cons_eq]
        split_ifs with hc
        · refine adapt_ro_fresh_eq (β := fun r => β r.succ) (fun r => msg r.succ)
            (fun r => recv r.succ) (fun r => hin r.succ) (injective_succ_round hinj) _ ce.2 _
            fun r => ?_
          rw [hce2, Function.update_of_ne]
          · exact hz r.succ
          · intro heq
            have := hinj (a₁ := ⟨r.succ, (z.1 r.succ).1⟩) (a₂ := ⟨0, xs.1⟩) heq
            simp only [Sigma.mk.injEq] at this
            exact Fin.succ_ne_zero r this.1
        · rfl
      · have h0 : ∀ (K : ProbComp (Chal × Cache H Chal))
            (tl : Chal × Cache H Chal → ProbComp (((r : Fin n) → β r.succ × Chal) ×
              (S × Cache H Chal))),
            Pr{let y ← K >>= fun ce => tl ce >>= fun p =>
              pure (Fin.cons (α := fun r => β r × Chal) (xs.1, ce.1) p.1, p.2)}[y = z] = 0 := by
          intro K tl
          rw [prEvent_bind_eq_tsum]
          refine tsum_eq_zero_iff.mpr fun ce => ?_
          rw [prEvent_cons_eq, ite_eq_right (fun h => hx (congrArg Prod.fst h)), mul_zero]
        rw [h0, h0]

end Socket
