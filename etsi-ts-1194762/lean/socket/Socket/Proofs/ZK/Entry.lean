-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZK.New

/-!
# P2.12 (S3′) One real attempt against one forgetting attempt

A real attempt of a Fiat–Shamir prover queries the oracle at `X = hashIn s a`; on abort the entry
`X ↦ c` stays in the cache. The **forgetting attempt** (`eF`) is the honest execution with a fresh
challenge, recording `X ↦ c` only when it returns a proof (`postA`). Followed by any continuation
that runs against the lazily sampled oracle (`G`, at most `R` queries, after the remaining `n`
attempts):

**`real_forget_tv`**: the two are within `k·β + [an abort is possible]·(n + R)·β` from a cache with
`k` points: `X` was cached (`commit_mem_le`), or the attempt aborted and the hidden entry is
queried later (`hidden_entry`, then the first message is unpredictable among the new points).
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]
variable {Stmt Wit Commit St Resp Proof : Type} {relB : Stmt → Wit → Bool}
  (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB) (hashIn : Stmt → Commit → H)
  (s : Stmt) (w : Wit)

/-- The state after an attempt with transcript `o`: the proof, and `X ↦ c` recorded if `X` was
not cached. -/
def postA (σ : Cache H Chal) : Option (Commit × Chal × Resp) → Option Proof × Cache H Chal
  | some (a, c, z) => (some (ep.toProof a c z), match σ (hashIn s a) with
      | some _ => σ
      | none => Function.update σ (hashIn s a) (some c))
  | none => (none, σ)

/-- The real prover with `n` attempts, then the continuation `G`, from cache `σ`. -/
noncomputable def eReal (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (σ : Cache H Chal) : ProbComp Bool :=
  Prod.fst <$> (simulateQ roImpl (ep.fsRun hashIn s w n >>= G)).run σ

/-- A forgetting attempt, then the real prover with `n` attempts on abort, then `G`. -/
noncomputable def eF (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (σ : Cache H Chal) : ProbComp Bool :=
  (postA ep hashIn s σ <$> ep.ids.honestExecution s w) >>= fun z => match z.1 with
    | some p => Prod.fst <$> (simulateQ roImpl (G (some p))).run z.2
    | none => eReal ep hashIn s w G n z.2

/-- An abort is possible. -/
def CanAbort : Prop :=
  ∃ x ∈ support (ep.ids.commit s w), ∃ c, none ∈ support (ep.ids.respond s w x.2 c)

theorem eReal_succ (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (σ : Cache H Chal) :
    eReal ep hashIn s w G (n + 1) σ = ep.ids.commit s w >>= fun x =>
      (roStep (hashIn s x.1)).run σ >>= fun y => ep.ids.respond s w x.2 y.1 >>= fun oz =>
        match oz with
        | some z => Prod.fst <$> (simulateQ roImpl (G (some (ep.toProof x.1 y.1 z)))).run y.2
        | none => eReal ep hashIn s w G n y.2 := by
  simp only [eReal, simulateQ_bind, StateT.run_bind, map_bind, run_fsRun_succ, bind_assoc,
    pure_bind]
  refine bind_congr fun x => bind_congr fun y => bind_congr fun oz => ?_
  cases oz <;> simp

theorem eF_eq (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n : ℕ)
    (σ : Cache H Chal) :
    eF ep hashIn s w G n σ = ep.ids.commit s w >>= fun x => ($ᵗ Chal) >>= fun c =>
      ep.ids.respond s w x.2 c >>= fun oz => match oz with
        | some z => Prod.fst <$> (simulateQ roImpl (G (some (ep.toProof x.1 c z)))).run
            (postA ep hashIn s σ (some (x.1, c, z))).2
        | none => eReal ep hashIn s w G n σ := by
  simp only [eF, IdenSchemeWithAbort.honestExecution, bind_map_left, bind_assoc, pure_bind]
  refine bind_congr fun x => bind_congr fun c => bind_congr fun oz => ?_
  cases oz <;> rfl

omit [DecidableEq H] [SampleableType Chal] in
theorem isQueryBoundP_liftComp_zero {α : Type} (oa : ProbComp α) :
    IsQueryBoundP (liftComp oa (unifSpec + (H →ₒ Chal))) (· matches .inr _) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t f ih =>
    simp only [liftComp_bind, liftComp_query]
    change IsQueryBoundP (liftM ((unifSpec + (H →ₒ Chal)).query (.inl t)) >>= _) _ 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp), fun u => by simpa using ih u⟩

omit [DecidableEq H] [SampleableType Chal] in
theorem isQueryBoundP_fsRun : ∀ n, IsQueryBoundP (ep.fsRun hashIn s w n) (· matches .inr _) n
  | 0 => by simp [EntryProver.fsRun]
  | n + 1 => by
      have hr : ∀ x : Commit × St, IsQueryBoundP
          ((liftM ((unifSpec + (H →ₒ Chal)).query (.inr (hashIn s x.1))) :
            OracleComp (unifSpec + (H →ₒ Chal)) Chal) >>= fun c =>
            liftComp (ep.ids.respond s w x.2 c) (unifSpec + (H →ₒ Chal)) >>= fun oz =>
              match oz with
              | some z => pure (some (ep.toProof x.1 c z))
              | none => ep.fsRun hashIn s w n) (· matches .inr _) (n + 1) := by
        intro x
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨Or.inr (by omega), fun c => ?_⟩
        have h2 := isQueryBoundP_bind (isQueryBoundP_liftComp_zero (H := H) (Chal := Chal)
          (ep.ids.respond s w x.2 c)) (ob := fun oz => match oz with
            | some z => pure (some (ep.toProof x.1 c z))
            | none => ep.fsRun hashIn s w n) (m := n) fun oz _ => by
              cases oz with
              | some z => simp
              | none => exact isQueryBoundP_fsRun n
        simpa using h2
      have h := isQueryBoundP_bind (isQueryBoundP_liftComp_zero (H := H) (Chal := Chal)
        (ep.ids.commit s w)) fun x _ => hr x
      rw [Nat.zero_add] at h
      exact h

open Classical in
/-- **One real attempt against one forgetting attempt.** -/
theorem real_forget_tv (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n R : ℕ)
    (hG : ∀ r, IsQueryBoundP (G r) (· matches .inr _) R) (hinj : Function.Injective (hashIn s))
    {β : ℝ≥0∞} (hcp : ∀ a₀, Pr{let x ← ep.ids.commit s w}[x.1 = a₀] ≤ β) (σ : Cache H Chal)
    (k : ℕ) (hσ : CacheSize σ k) :
    letI : MeasurableSpace Bool := ⊤
    measureETVDist (eReal ep hashIn s w G (n + 1) σ) (eF ep hashIn s w G n σ) ≤
      k * β + (if CanAbort ep s w then ((n + R : ℕ) : ℝ≥0∞) else 0) * β := by
  classical
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace (Commit × St) := ⊤
  let : MeasurableSpace Chal := ⊤
  let : MeasurableSpace (Option Resp) := ⊤
  let GG := ep.fsRun hashIn s w n >>= G
  let P : H → ℝ≥0∞ := fun X => Pr{let z ← (simulateQ roImpl GG).run σ}[(z.2 X).isSome]
  let ab : Commit × St → Prop := fun x => ∃ c, none ∈ support (ep.ids.respond s w x.2 c)
  rw [eReal_succ, eF_eq]
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
    Measurable.of_discrete (fun x => if (σ (hashIn s x.1)).isSome then 1 else
      if ab x then P (hashIn s x.1) else 0)
    (ae_evalDist_of_forall_mem_support _ fun x hx => ?_)).trans ?_
  · by_cases hc : (σ (hashIn s x.1)).isSome
    · simp only [hc, ↓reduceIte]
      exact measureETVDist_le_one _ _
    · have hX : σ (hashIn s x.1) = none := Option.not_isSome_iff_eq_none.mp hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [roStep_run_fresh _ _ hX, bind_map_left]
      refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
        Measurable.of_discrete (fun _ => if ab x then P (hashIn s x.1) else 0)
        (ae_of_all _ fun c => ?_)).trans ?_
      · refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
          Measurable.of_discrete (fun oz => match oz with
            | some _ => 0
            | none => P (hashIn s x.1))
          (ae_of_all _ fun oz => ?_)).trans ?_
        · cases oz with
          | some z =>
            simp only [postA, hX]
            rw [measureETVDist_self]
          | none =>
            exact hidden_entry GG σ (hashIn s x.1) c hX
        · by_cases hab : ab x
          · simp only [hab, ↓reduceIte]
            calc _ ≤ ∫⁻ _, P (hashIn s x.1) ∂𝒟[ep.ids.respond s w x.2 c] :=
                  lintegral_mono fun oz => by cases oz <;> simp
              _ ≤ _ := by
                  rw [lintegral_const]
                  exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)
          · simp only [hab, ↓reduceIte]
            refine le_of_eq ((lintegral_eq_zero_iff Measurable.of_discrete).2
              (ae_evalDist_of_forall_mem_support _ fun oz hoz => ?_))
            cases oz with
            | some z => rfl
            | none => exact absurd ⟨c, hoz⟩ hab
      · rw [lintegral_const]
        exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)
  · have hGG : IsQueryBoundP GG (· matches .inr _) (n + R) :=
      isQueryBoundP_bind (isQueryBoundP_fsRun ep hashIn s w n) fun r _ => hG r
    let c₀ : ℝ≥0∞ := if CanAbort ep s w then 1 else 0
    let φ : Commit × St → Cache H Chal → Prop := fun x z =>
      (σ (hashIn s x.1)).isSome = false ∧ (z (hashIn s x.1)).isSome
    calc _ ≤ ∫⁻ x, ((if (σ (hashIn s x.1)).isSome then 1 else 0) +
          c₀ * Pr{let z ← (simulateQ roImpl GG).run σ}[φ x z.2]) ∂𝒟[ep.ids.commit s w] := by
          refine lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ fun x hx => ?_)
          by_cases hc : (σ (hashIn s x.1)).isSome
          · simp [hc]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, zero_add]
            by_cases hab : ab x
            · have hca : CanAbort ep s w := ⟨x, hx, hab⟩
              simp only [hab, ↓reduceIte, c₀, hca, one_mul, φ]
              exact le_of_eq (prEvent_congr _ _ _ fun z => by simp [hc])
            · simp [hab]
      _ = Pr{let x ← ep.ids.commit s w}[(σ (hashIn s x.1)).isSome] +
          c₀ * Pr{let p ← (ep.ids.commit s w >>= fun x =>
            (fun z => (x, z)) <$> (simulateQ roImpl GG).run σ)}[φ p.1 p.2.2] := by
          rw [lintegral_add_left Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete]
          congr 1
          · have := prEvent_bind_eq_lintegral_of_discrete (ep.ids.commit s w) pure
              (fun x => (σ (hashIn s x.1)).isSome = true)
            rw [bind_pure] at this
            rw [this]
            refine lintegral_congr fun x => ?_
            simp
          · rw [prEvent_bind_eq_lintegral_of_discrete]
            congr 1
            refine lintegral_congr fun x => ?_
            simp only [Functor.map_map]
      _ ≤ (k : ℝ≥0∞) * β + c₀ * (((n + R : ℕ) : ℝ≥0∞) * β) := by
          refine add_le_add (commit_cached_le ep hashIn s σ w hinj hcp hσ) ?_
          gcongr
          let : MeasurableSpace (Bool × Cache H Chal) := ⊤
          have hswap : Pr{let p ← (ep.ids.commit s w >>= fun x =>
              (fun z => (x, z)) <$> (simulateQ roImpl GG).run σ)}[φ p.1 p.2.2] =
              Pr{let p ← ((simulateQ roImpl GG).run σ >>= fun z =>
                (fun x => (x, z)) <$> ep.ids.commit s w)}[φ p.1 p.2.2] := by
            simp only [map_bind, Functor.map_map]
            exact prEvent_bind_map_swap _ _ (fun (x : Commit × St) (z : Bool × Cache H Chal) =>
              φ x z.2)
          rw [hswap, prEvent_bind_eq_lintegral_of_discrete]
          calc _ ≤ ∫⁻ _z, ((n + R : ℕ) : ℝ≥0∞) * β ∂𝒟[(simulateQ roImpl GG).run σ] := by
                refine lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ fun z hz => ?_)
                obtain ⟨l, hl, hm⟩ := roImpl_new GG (n + R) σ hGG z hz
                simp only [Functor.map_map]
                refine (prEvent_mono _ _ (fun x => hashIn s x.1 ∈ l) fun x hx => ?_).trans
                  ((commit_mem_le ep hashIn s w hinj hcp l).trans ?_)
                · rcases hm _ hx.2 with e | e
                  · rw [hx.1] at e; cases e
                  · exact e
                · gcongr
            _ ≤ _ := by
                rw [lintegral_const]
                exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)
      _ = _ := by
          simp only [c₀]
          split_ifs <;> ring

end Socket
