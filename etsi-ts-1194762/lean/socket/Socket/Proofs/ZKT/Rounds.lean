-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree.StatAttempt
import Socket.Proofs.ZK.SimEntry

/-!
# P3.11 (S3′_T) Rounds: programming, uniform challenges, query counts

* `progAll`: every round's input programmed with its challenge, in order, a cached point left as
  it is (`progAll_run`: the simulator's programming); with jointly injective inputs, none cached,
  it is `updAll` (`progAll_eq_updAll`); `updAll` leaves other points (`updAll_of_ne`) and caches
  no others (`updAll_isSome`);
* `unifRounds_eq`, `honest_eq`: the honest execution draws its challenge vector first;
* `isQueryBoundP_fsRunT`: `n` attempts of a `μ`-round prover make at most `n·μ` queries;
* `list_mem_le`: an unpredictable value's hash input lies in a list of `L` points with probability
  at most `L·β`.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- Every round's input programmed with its challenge, in order; a cached point is left. -/
def progAll : ∀ {n : ℕ} {β : Fin n → Type}, ((r : Fin n) → β r → H) → Cache H Chal →
    ((r : Fin n) → β r × Chal) → Cache H Chal
  | 0, _, _, σ, _ => σ
  | _ + 1, β, hin, σ, tr => progAll (β := fun r => β r.succ) (fun r => hin r.succ)
      (match σ (hin 0 (tr 0).1) with
        | some _ => σ
        | none => Function.update σ (hin 0 (tr 0).1) (some (tr 0).2))
      (fun r => tr r.succ)

omit [SampleableType Chal] in
theorem progAll_run : ∀ {n : ℕ} {β : Fin n → Type} (hin : (r : Fin n) → β r → H)
    (σ : Cache H Chal) (tr : (r : Fin n) → β r × Chal),
    Prod.snd <$> (seqDep (M := StateT (Cache H Chal) ProbComp) (β := fun _ => Bool) fun r =>
      program (hin r (tr r).1) (tr r).2).run σ = pure (progAll hin σ tr)
  | 0, β, hin, σ, tr => by simp [seqDep, progAll]
  | n + 1, β, hin, σ, tr => by
      simp only [seqDep, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
      have ih := fun σ' => progAll_run (β := fun r => β r.succ) (fun r => hin r.succ) σ'
        (fun r => tr r.succ)
      simp only [← bind_pure_comp] at ih
      simp only [ih, program_run]
      cases hX : σ (hin 0 (tr 0).1) <;> simp [progAll, hX]

omit [SampleableType Chal] in
theorem progAll_eq_updAll : ∀ {n : ℕ} {β : Fin n → Type} (hin : (r : Fin n) → β r → H),
    Function.Injective (fun p : (r : Fin n) × β r => hin p.1 p.2) →
    ∀ (σ : Cache H Chal) (tr : (r : Fin n) → β r × Chal), (∀ r, σ (hin r (tr r).1) = none) →
      progAll hin σ tr = updAll hin σ (fun r => (tr r).1) (fun r => (tr r).2)
  | 0, β, hin, _, σ, tr, _ => rfl
  | n + 1, β, hin, hinj, σ, tr, h => by
      simp only [progAll, updAll, h 0]
      refine progAll_eq_updAll (β := fun r => β r.succ) (fun r => hin r.succ)
        (injective_succ_round hinj) _ _ fun r => ?_
      rw [Function.update_of_ne]
      · exact h r.succ
      · intro heq
        have := hinj (a₁ := ⟨r.succ, (tr r.succ).1⟩) (a₂ := ⟨0, (tr 0).1⟩) heq
        simp only [Sigma.mk.injEq] at this
        exact Fin.succ_ne_zero r this.1

omit [SampleableType Chal] in
theorem updAll_of_ne : ∀ {n : ℕ} {β : Fin n → Type} (hin : (r : Fin n) → β r → H)
    (σ : Cache H Chal) (xs : (r : Fin n) → β r) (c : Fin n → Chal) (x : H),
    (∀ r, hin r (xs r) ≠ x) → updAll hin σ xs c x = σ x
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, β, hin, σ, xs, c, x, h => by
      simp only [updAll]
      rw [updAll_of_ne (β := fun r => β r.succ) _ _ _ _ x fun r => h r.succ,
        Function.update_of_ne (Ne.symm (h 0))]

omit [SampleableType Chal] in
theorem updAll_isSome : ∀ {n : ℕ} {β : Fin n → Type} (hin : (r : Fin n) → β r → H)
    (σ : Cache H Chal) (xs : (r : Fin n) → β r) (c : Fin n → Chal) (x : H),
    (updAll hin σ xs c x).isSome = true → (σ x).isSome = true ∨ ∃ r, hin r (xs r) = x
  | 0, _, _, _, _, _, _, h => Or.inl h
  | n + 1, β, hin, σ, xs, c, x, h => by
      simp only [updAll] at h
      rcases updAll_isSome (β := fun r => β r.succ) _ _ _ _ x h with h1 | ⟨r, hr⟩
      · by_cases e : x = hin 0 (xs 0)
        · exact Or.inr ⟨0, e.symm⟩
        · rw [Function.update_of_ne e] at h1
          exact Or.inl h1
      · exact Or.inr ⟨r.succ, hr⟩

/-- **Rounds with uniform challenges draw the challenge vector first.** -/
theorem unifRounds_eq {S : Type} : ∀ {n : ℕ} {β : Fin n → Type}
    (msg : (r : Fin n) → S → ProbComp (β r × S)) (recv : (r : Fin n) → S → Chal → S) (st : S),
    (seqDep (M := StateT S ProbComp) (β := fun r => β r × Chal) fun r => StateT.mk fun st =>
      msg r st >>= fun xs => ($ᵗ Chal) >>= fun c => pure ((xs.1, c), recv r xs.2 c)).run st =ᵈ
      (($ᵗ (Fin n → Chal)) >>= fun c =>
        (fun p => ((fun r => (p.1 r, c r)), p.2)) <$> (fixRounds msg recv c).run st)
  | 0, β, msg, recv, st => by
      simp only [fixRounds, seqDep, StateT.run_pure, map_pure]
      have e : ∀ c : Fin 0 → Chal,
          ((fun r => ((fun i => Fin.elim0 i : (r : Fin 0) → β r) r, c r)) :
            (r : Fin 0) → β r × Chal) = fun i => Fin.elim0 i :=
        fun c => funext fun i => i.elim0
      simp only [e]
      exact (EvalDistEq.bind_const _ _).symm
  | n + 1, β, msg, recv, st => by
      simp only [seqDep, StateT.run_bind, StateT.run_mk, StateT.run_pure, bind_assoc, pure_bind]
      have ih := fun st' => unifRounds_eq (β := fun r => β r.succ) (fun r => msg r.succ)
        (fun r => recv r.succ) st'
      refine (EvalDistEq.bind_right _ fun (xs : β 0 × S) => EvalDistEq.bind_right _
        fun (c₀ : Chal) => EvalDistEq.bind_left (ih (recv 0 xs.2 c₀)) _).trans ?_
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
      simp only [e1]
      rfl

variable {μ : ℕ} {Stmt Wit Resp Proof : Type} {Pre : Fin μ → Type}
  (rp : RoundProver μ Stmt Wit Pre Chal Resp Proof)

/-- **The honest execution draws its challenge vector first.** -/
theorem honest_eq (s : Stmt) (w : Wit) :
    rp.honestExecution s w =ᵈ (($ᵗ (Fin μ → Chal)) >>= fun c =>
      (fun a : ((r : Fin μ) → Pre r) × Option Resp =>
        a.2.map fun z => ((fun r => (a.1 r, c r)), z)) <$> rp.attemptAt s w c) := by
  unfold RoundProver.honestExecution
  change (rp.init s w >>= fun st => (seqDep (M := StateT rp.St ProbComp)
    (β := fun r => Pre r × Chal) fun r => StateT.mk fun st =>
      rp.msg r s w st >>= fun xs => ($ᵗ Chal) >>= fun c =>
        pure ((xs.1, c), rp.recv r xs.2 c)).run st >>= fun p =>
          rp.resp s w p.2 >>= fun oz => pure (oz.map fun z => (p.1, z))) =ᵈ _
  refine (EvalDistEq.bind_right _ fun st =>
    EvalDistEq.bind_left (unifRounds_eq (fun r => rp.msg r s w) rp.recv st) _).trans ?_
  simp only [bind_map_left, bind_assoc]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun c => ?_)
  have e : (rp.init s w >>= fun st =>
      (fixRounds (fun r => rp.msg r s w) rp.recv c).run st >>= fun a => rp.resp s w a.2 >>=
        fun oz => pure (oz.map fun z => ((fun r => (a.1 r, c r)), z))) =
      (fun a : ((r : Fin μ) → Pre r) × Option Resp =>
        a.2.map fun z => ((fun r => (a.1 r, c r)), z)) <$> rp.attemptAt s w c := by
    simp only [RoundProver.attemptAt, fixRounds, map_bind, map_pure]
  rw [← e]

omit [DecidableEq H] [SampleableType Chal] in
theorem isQueryBoundP_seqDep_stateT {S : Type} : ∀ {n : ℕ} {β : Fin n → Type}
    (f : (i : Fin n) → StateT S (OracleComp (unifSpec + (H →ₒ Chal))) (β i)) (wq : Fin n → ℕ),
    (∀ i st, IsQueryBoundP ((f i).run st) (· matches .inr _) (wq i)) →
    ∀ st, IsQueryBoundP ((seqDep f).run st) (· matches .inr _) (∑ i, wq i)
  | 0, _, _, _, _, _ => by simp [seqDep]
  | n + 1, β, f, wq, hf, st => by
      simp only [seqDep, StateT.run_bind, StateT.run_pure]
      rw [Fin.sum_univ_succ]
      refine isQueryBoundP_bind (hf 0 st) fun a _ => ?_
      rw [← add_zero (∑ i : Fin n, wq i.succ)]
      exact isQueryBoundP_bind (isQueryBoundP_seqDep_stateT (β := fun i => β i.succ)
        (fun i => f i.succ) (fun i => wq i.succ) (fun i => hf i.succ) a.2) fun _ _ => by simp

omit [DecidableEq H] [SampleableType Chal] in
theorem isQueryBoundP_fsRounds (hin : (r : Fin μ) → Stmt → Pre r → H) (s : Stmt) (w : Wit)
    (st : rp.St) :
    IsQueryBoundP ((rp.fsRounds hin s w).run st) (· matches .inr _) μ := by
  unfold RoundProver.fsRounds
  refine (isQueryBoundP_seqDep_stateT _ (fun _ => 1) (fun r st => ?_) st).mono (by simp)
  simp only [StateT.run_mk]
  rw [← zero_add 1]
  refine isQueryBoundP_bind (isQueryBoundP_liftComp_zero _) fun xs _ => ?_
  obtain ⟨x, st'⟩ := xs
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (by omega), fun c => by simp⟩

omit [SampleableType Chal] in
/-- `n` attempts make at most `n·μ` queries. -/
theorem isQueryBoundP_fsRunT (hin : (r : Fin μ) → Stmt → Pre r → H) (s : Stmt) (w : Wit) :
    ∀ n, IsQueryBoundP (rp.fsRun hin s w n) (· matches .inr _) (n * μ)
  | 0 => by simp [RoundProver.fsRun]
  | n + 1 => by
      simp only [RoundProver.fsRun]
      refine (isQueryBoundP_bind (isQueryBoundP_liftComp_zero _) fun st _ =>
        isQueryBoundP_bind (isQueryBoundP_fsRounds rp hin s w st) fun p _ =>
          (?_ : IsQueryBoundP _ _ (0 + n * μ))).mono (le_of_eq (by ring))
      obtain ⟨tr, st'⟩ := p
      refine isQueryBoundP_bind (isQueryBoundP_liftComp_zero _) fun oz _ => ?_
      cases oz with
      | some z => simp
      | none => exact isQueryBoundP_fsRunT hin s w n

end Socket

namespace Socket

variable {H : Type}

/-- An unpredictable value's hash input lies in a list of `L` points with probability `≤ L·β`. -/
theorem list_mem_le {α X : Type} (mx : ProbComp α) (f : α → X) (g : X → H)
    (hg : Function.Injective g) {β : ℝ≥0∞} (hb : ∀ x₀, Pr{let a ← mx}[f a = x₀] ≤ β)
    (l : List H) : Pr{let a ← mx}[g (f a) ∈ l] ≤ l.length * β := by
  classical
  calc _ ≤ Pr{let a ← mx}[∃ h ∈ l.toFinset, g (f a) = h] :=
        prEvent_mono _ _ _ fun a ha => ⟨_, List.mem_toFinset.mpr ha, rfl⟩
    _ ≤ ∑ h ∈ l.toFinset, Pr{let a ← mx}[g (f a) = h] := prEvent_exists_finset_le _ _ _
    _ ≤ ∑ _h ∈ l.toFinset, β := Finset.sum_le_sum fun h _ => by
        by_cases hex : ∃ x₀, g x₀ = h
        · obtain ⟨x₀, rfl⟩ := hex
          exact (prEvent_mono _ _ _ fun a ha => hg ha).trans (hb x₀)
        · push Not at hex
          exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun a => hex (f a)) zero_le
    _ ≤ l.length * β := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast List.toFinset_card_le l

end Socket
