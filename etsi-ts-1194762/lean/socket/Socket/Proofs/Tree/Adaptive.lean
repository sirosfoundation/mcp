-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.Perfect
import Socket.Honest

/-!
# P3.2 Adaptive challenges from a witness-free source, over many rounds

`n` rounds of a prover (`msg r`: a message and a new state; `recv r`: the challenge enters the
state) against
* fixed challenges `c` (`fixRounds`), or
* a witness-free source `K r x e` (`adaptRounds`): the challenge and a new environment from the
  round's message and the environment (for the random oracle: its answer at the round's hash input
  and the new cache).

**`adapt_eq`**: if, for every fixed challenge vector, two provers' messages and final outputs have
the same distribution, so have their adaptive runs, with the challenges and the final
environment. Round by round with `fixChalY` (`fixChal` with the source's whole answer passed on),
by induction on the number of rounds.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

/-- `fixChal` with the source's whole answer passed on to the rest. -/
theorem fixChalY {A S Y Z : Type} (com₁ com₂ : ProbComp (A × S)) (r₁ r₂ : S → Y → ProbComp Z)
    (K : A → ProbComp Y)
    (h : ∀ y, (com₁ >>= fun x => r₁ x.2 y >>= fun z => pure (x.1, z)) =ᵈ
      (com₂ >>= fun x => r₂ x.2 y >>= fun z => pure (x.1, z))) :
    (com₁ >>= fun x => K x.1 >>= fun y => r₁ x.2 y >>= fun z => pure (x.1, y, z)) =ᵈ
      (com₂ >>= fun x => K x.1 >>= fun y => r₂ x.2 y >>= fun z => pure (x.1, y, z)) := by
  refine evalDistEq_of_forall_eq _ _ fun t₀ => ?_
  obtain ⟨a₀, y₀, z₀⟩ := t₀
  have key : ∀ (com : ProbComp (A × S)) (r : S → Y → ProbComp Z),
      Pr{let t ← com >>= fun x => K x.1 >>= fun y => r x.2 y >>= fun z => pure (x.1, y, z)}[
        t = (a₀, y₀, z₀)] =
      Pr{let t ← (com >>= fun x => r x.2 y₀ >>= fun z => pure (x.1, z)) >>= fun az =>
        K az.1 >>= fun y => pure (az.1, y, az.2)}[t = (a₀, y₀, z₀)] := by
    intro com r
    simp only [bind_assoc, pure_bind]
    refine prEvent_bind_congr_eq _ _ _ _ fun x => ?_
    calc _ = Pr{let t ← K x.1 >>= fun y => r x.2 y₀ >>= fun z => pure (x.1, y, z)}[
          t = (a₀, y₀, z₀)] := by
          refine prEvent_bind_congr_eq _ _ _ _ fun y => ?_
          by_cases hy : y = y₀
          · rw [hy]
          · simp [hy]
      _ = _ := (EvalDistEq.bind_bind_swap (K x.1) (r x.2 y₀)
          fun y z => pure (x.1, y, z)).prEvent_eq _
  rw [key com₁ r₁, key com₂ r₂]
  exact (EvalDistEq.bind (h y₀) fun _ => EvalDistEq.rfl).prEvent_eq _

theorem evalDistEq_map {α β : Type} (f : α → β) {mx my : ProbComp α} (h : mx =ᵈ my) :
    f <$> mx =ᵈ f <$> my := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact EvalDistEq.bind h fun _ => EvalDistEq.rfl

/-- Equal distributions after an injective map are equal. -/
theorem evalDistEq_of_map_injective {α β : Type} (f : α → β) (hf : Function.Injective f)
    (mx my : ProbComp α) (h : f <$> mx =ᵈ f <$> my) : mx =ᵈ my := by
  refine evalDistEq_of_forall_eq _ _ fun x => ?_
  have e : ∀ mz : ProbComp α, Pr{let y ← mz}[y = x] = Pr{let y ← f <$> mz}[y = f x] := by
    intro mz
    rw [prEvent_map]
    exact prEvent_congr _ _ _ fun y => ⟨fun h => h ▸ rfl, fun h => hf h⟩
  rw [e mx, e my]
  exact h.prEvent_eq _

variable {S E Chal Z : Type}

/-- The rounds against a witness-free source of challenges `K`, with an environment. -/
def adaptRounds {n : ℕ} {β : Fin n → Type} (msg : (r : Fin n) → S → ProbComp (β r × S))
    (recv : (r : Fin n) → S → Chal → S) (K : (r : Fin n) → β r → E → ProbComp (Chal × E)) :
    StateT (S × E) ProbComp ((r : Fin n) → β r × Chal) :=
  seqDep (β := fun r => β r × Chal) fun r => StateT.mk fun p =>
    msg r p.1 >>= fun xs => K r xs.1 p.2 >>= fun ce => pure ((xs.1, ce.1), (recv r xs.2 ce.1, ce.2))

/-- The rounds at fixed challenges `c`. -/
def fixRounds {n : ℕ} {β : Fin n → Type} (msg : (r : Fin n) → S → ProbComp (β r × S))
    (recv : (r : Fin n) → S → Chal → S) (c : Fin n → Chal) :
    StateT S ProbComp ((r : Fin n) → β r) :=
  seqDep (β := β) fun r => StateT.mk fun st =>
    msg r st >>= fun xs => pure (xs.1, recv r xs.2 (c r))

theorem adaptRounds_succ {n : ℕ} {β : Fin (n + 1) → Type}
    (msg : (r : Fin (n + 1)) → S → ProbComp (β r × S)) (recv : (r : Fin (n + 1)) → S → Chal → S)
    (K : (r : Fin (n + 1)) → β r → E → ProbComp (Chal × E)) (st : S) (e : E) :
    (adaptRounds msg recv K).run (st, e) = msg 0 st >>= fun xs => K 0 xs.1 e >>= fun ce =>
      (adaptRounds (β := fun r => β r.succ) (fun r => msg r.succ) (fun r => recv r.succ)
        (fun r => K r.succ)).run (recv 0 xs.2 ce.1, ce.2) >>= fun p =>
          pure (Fin.cons (α := fun r => β r × Chal) (xs.1, ce.1) p.1, p.2) := by
  simp only [adaptRounds, seqDep, StateT.run_bind, StateT.run_mk, StateT.run_pure, bind_assoc,
    pure_bind]

theorem fixRounds_succ {n : ℕ} {β : Fin (n + 1) → Type}
    (msg : (r : Fin (n + 1)) → S → ProbComp (β r × S)) (recv : (r : Fin (n + 1)) → S → Chal → S)
    (c : Fin (n + 1) → Chal) (st : S) :
    (fixRounds msg recv c).run st = msg 0 st >>= fun xs =>
      (fixRounds (β := fun r => β r.succ) (fun r => msg r.succ) (fun r => recv r.succ)
        (fun r => c r.succ)).run (recv 0 xs.2 (c 0)) >>= fun p =>
          pure (Fin.cons (α := β) xs.1 p.1, p.2) := by
  simp only [fixRounds, seqDep, StateT.run_bind, StateT.run_mk, StateT.run_pure, bind_assoc,
    pure_bind]

/-- **Adaptive challenges from a witness-free source.** -/
theorem adapt_eq : ∀ {n : ℕ} {β : Fin n → Type} (msg₁ msg₂ : (r : Fin n) → S → ProbComp (β r × S))
    (recv : (r : Fin n) → S → Chal → S) (K : (r : Fin n) → β r → E → ProbComp (Chal × E))
    {T : Type} (D₁ D₂ : ProbComp (T × S)) (fin₁ fin₂ : S → ProbComp Z),
    (∀ c : Fin n → Chal, (D₁ >>= fun d => (fixRounds msg₁ recv c).run d.2 >>= fun p =>
        fin₁ p.2 >>= fun z => pure (d.1, p.1, z)) =ᵈ
      (D₂ >>= fun d => (fixRounds msg₂ recv c).run d.2 >>= fun p =>
        fin₂ p.2 >>= fun z => pure (d.1, p.1, z))) →
    ∀ e : E, (D₁ >>= fun d => (adaptRounds msg₁ recv K).run (d.2, e) >>= fun p =>
        fin₁ p.2.1 >>= fun z => pure (d.1, p.1, z, p.2.2)) =ᵈ
      (D₂ >>= fun d => (adaptRounds msg₂ recv K).run (d.2, e) >>= fun p =>
        fin₂ p.2.1 >>= fun z => pure (d.1, p.1, z, p.2.2))
  | 0, β, msg₁, msg₂, recv, K, T, D₁, D₂, fin₁, fin₂, h, e => by
      have h0 := EvalDistEq.bind (h fun i => i.elim0) fun q =>
        (EvalDistEq.rfl : (pure (q.1, (fun i => Fin.elim0 i : (r : Fin 0) → β r × Chal), q.2.2, e) :
          ProbComp _) =ᵈ _)
      simpa only [fixRounds, adaptRounds, seqDep, StateT.run_pure, pure_bind, bind_assoc] using h0
  | n + 1, β, msg₁, msg₂, recv, K, T, D₁, D₂, fin₁, fin₂, h, e => by
      -- the first round, then the rest as a continuation (`fixChalY`)
      let com : ProbComp (T × S) → ((r : Fin (n + 1)) → S → ProbComp (β r × S)) →
          ProbComp ((T × β 0) × S) := fun D msg =>
        D >>= fun d => msg 0 d.2 >>= fun xs => pure ((d.1, xs.1), xs.2)
      let Kc : T × β 0 → ProbComp (Chal × E) := fun a => K 0 a.2 e
      let rr : ((r : Fin (n + 1)) → S → ProbComp (β r × S)) → (S → ProbComp Z) → S → Chal × E →
          ProbComp (((r : Fin n) → β r.succ × Chal) × Z × E) := fun msg fin st y =>
        (adaptRounds (β := fun r => β r.succ) (fun r => msg r.succ) (fun r => recv r.succ)
          (fun r => K r.succ)).run (recv 0 st y.1, y.2) >>= fun p =>
            fin p.2.1 >>= fun z => pure (p.1, z, p.2.2)
      let Φ : (T × β 0) × (Chal × E) × (((r : Fin n) → β r.succ × Chal) × Z × E) →
          T × ((r : Fin (n + 1)) → β r × Chal) × Z × E := fun q =>
        (q.1.1, Fin.cons (α := fun r => β r × Chal) (q.1.2, q.2.1.1) q.2.2.1, q.2.2.2.1,
          q.2.2.2.2)
      have eL : ∀ (D : ProbComp (T × S)) (msg : (r : Fin (n + 1)) → S → ProbComp (β r × S))
          (fin : S → ProbComp Z),
          (D >>= fun d => (adaptRounds msg recv K).run (d.2, e) >>= fun p =>
            fin p.2.1 >>= fun z => pure (d.1, p.1, z, p.2.2)) =
          Φ <$> (com D msg >>= fun x => Kc x.1 >>= fun y => rr msg fin x.2 y >>= fun z =>
            pure (x.1, y, z)) := by
        intro D msg fin
        simp only [adaptRounds_succ, com, Kc, rr, Φ, map_bind, map_pure, bind_assoc, pure_bind]
      rw [eL, eL]
      refine evalDistEq_map Φ (fixChalY _ _ _ _ Kc fun y => ?_)
      -- the rest, by the induction hypothesis
      let D' : ProbComp (T × S) → ((r : Fin (n + 1)) → S → ProbComp (β r × S)) →
          ProbComp ((T × β 0) × S) := fun D msg =>
        com D msg >>= fun x => pure (x.1, recv 0 x.2 y.1)
      have eR : ∀ (D : ProbComp (T × S)) (msg : (r : Fin (n + 1)) → S → ProbComp (β r × S))
          (fin : S → ProbComp Z),
          (com D msg >>= fun x => rr msg fin x.2 y >>= fun z => pure (x.1, z)) =
          (D' D msg >>= fun d => (adaptRounds (β := fun r => β r.succ) (fun r => msg r.succ)
            (fun r => recv r.succ) (fun r => K r.succ)).run (d.2, y.2) >>= fun p =>
              fin p.2.1 >>= fun z => pure (d.1, p.1, z, p.2.2)) := by
        intro D msg fin
        simp only [D', com, rr, bind_assoc, pure_bind]
      rw [eR, eR]
      refine adapt_eq (β := fun r => β r.succ) (fun r => msg₁ r.succ) (fun r => msg₂ r.succ)
        (fun r => recv r.succ) (fun r => K r.succ) (D' D₁ msg₁) (D' D₂ msg₂) fin₁ fin₂
        (fun c' => ?_) y.2
      let Ψ : (T × β 0) × ((r : Fin n) → β r.succ) × Z → T × ((r : Fin (n + 1)) → β r) × Z :=
        fun q => (q.1.1, Fin.cons (α := β) q.1.2 q.2.1, q.2.2)
      have hΨ : Function.Injective Ψ := by
        rintro ⟨⟨t, x⟩, xs, z⟩ ⟨⟨t', x'⟩, xs', z'⟩ hq
        simp only [Ψ, Prod.mk.injEq] at hq
        obtain ⟨rfl, hc, rfl⟩ := hq
        obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp hc
        rfl
      refine evalDistEq_of_map_injective Ψ hΨ _ _ ?_
      have eF : ∀ (D : ProbComp (T × S)) (msg : (r : Fin (n + 1)) → S → ProbComp (β r × S))
          (fin : S → ProbComp Z),
          Ψ <$> (D' D msg >>= fun d => (fixRounds (β := fun r => β r.succ) (fun r => msg r.succ)
            (fun r => recv r.succ) c').run d.2 >>= fun p => fin p.2 >>= fun z =>
              pure (d.1, p.1, z)) =
          (D >>= fun d => (fixRounds msg recv (Fin.cons y.1 c')).run d.2 >>= fun p =>
            fin p.2 >>= fun z => pure (d.1, p.1, z)) := by
        intro D msg fin
        simp only [fixRounds_succ, D', com, Ψ, map_bind, map_pure, bind_assoc, pure_bind,
          Fin.cons_zero, Fin.cons_succ]
      rw [eF, eF]
      exact h (Fin.cons y.1 c')

end Socket
