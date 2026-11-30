-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.Handler

/-!
# P2.3 The prover phase: a whole certified run

- `simulate_inv`: `Inv` holds after a certified run, and the basis only grows;
- `simulate_bad`: after a run with at most `n` hash requests, some recorded challenge is bad
  with probability at most `n·ℓ/N`.
-/

namespace Agm

open OracleComp OracleSpec GroupModel.Interaction
open scoped ENNReal

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out E : Type} {ER : E → Type}
variable [DecidableEq F] [DecidableEq H] [DecidableEq G]

omit [AddCommGroup G] [DecidableEq G] in
/-- The certificate's basis after a reply is the handler's basis after the step. -/
theorem extend_basis {st t : List G} (reply : Groups (Grp G)) (h : t = st ++ reply ()) :
    extend (fun _ : Unit => st) reply = fun _ => t := by
  funext u
  cases u
  simp [extend, h]

omit [DecidableEq F] in
/-- `Inv` holds after a certified run. -/
theorem simulate_inv (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (env : Env unifSpec G E ER)
    (prog : OracleComp (explainedSpec F (Grp G) (Req H E) (Reply F ER)) (Explained F Out (Grp G)))
    (st : GState F G H env.σ) (hst : Inv A st) (halg : IsAlgebraic (fun _ => st.basis) prog)
    (out : Explained F Out (Grp G)) (t : GState F G H env.σ)
    (h : (out, t) ∈ support ((simulateQ (handler A env) prog).run st)) : Inv A t := by
  induction prog using OracleComp.inductionOn generalizing st out t with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact hst
  | query_bind q next ih =>
      obtain ⟨hq, hn⟩ := (isAlgebraic_query _ _ _).mp halg
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at h
      rw [mem_support_bind_iff] at h
      obtain ⟨⟨reply, st'⟩, hr, h⟩ := h
      have hstep := handler_step A env st hst q hq reply st' hr
      refine ih reply st' hstep.1 ?_ out t h
      rw [← extend_basis reply.groups hstep.2]
      exact hn reply

/-- **The bad-challenge bound of the prover phase**: `Pr[StBad] ≤ n·ℓ/N` for at most `n` hash
requests. -/
theorem simulate_bad [Fintype F] (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (hB : A.BadBound) (env : Env unifSpec G E ER)
    (prog : OracleComp (explainedSpec F (Grp G) (Req H E) (Reply F ER)) (Explained F Out (Grp G)))
    (n : ℕ) (hq : IsQueryBoundP prog (fun x => x.value.data.isHash = true) n)
    (st : GState F G H env.σ) (hst : Inv A st) (hnb : ¬ StBad A st)
    (halg : IsAlgebraic (fun _ => st.basis) prog) :
    Pr{let p ← (simulateQ (handler A env) prog).run st}[StBad A p.2] ≤
      n * ((A.ell : ℝ≥0∞) / Fintype.card F) := by
  induction prog using OracleComp.inductionOn generalizing st n with
  | pure out => simp [hnb]
  | query_bind q next ih =>
      rw [isQueryBoundP_query_bind_iff] at hq
      obtain ⟨hqv, hn⟩ := (isAlgebraic_query _ _ _).mp halg
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      have hstep := handler_bad A hB env st hst hnb q
      have htail : ∀ p ∈ support ((handler A env q).run st), ¬ StBad A p.2 →
          Pr{let z ← (simulateQ (handler A env) (next p.1)).run p.2}[StBad A z.2] ≤
            ((if q.value.data.isHash = true then n - 1 else n : ℕ) : ℝ≥0∞) *
              ((A.ell : ℝ≥0∞) / Fintype.card F) := by
        intro p hp hpb
        have hs := handler_step A env st hst q hqv p.1 p.2 hp
        refine ih p.1 _ (hq.2 p.1) p.2 hs.1 hpb ?_
        rw [← extend_basis p.1.groups hs.2]
        exact hn p.1
      refine (prEvent_bind_le_prEvent_add_of_support _ _ _ _ htail).trans
        ((add_le_add hstep le_rfl).trans ?_)
      by_cases hh : q.value.data.isHash = true
      · have hpos : 0 < n := hq.1.resolve_left (not_not.mpr hh)
        simp only [hh, ite_true]
        rw [← one_add_mul, ← Nat.cast_one, ← Nat.cast_add]
        have he : 1 + (n - 1) = n := by omega
        rw [he]
      · simp [hh]

end Agm
