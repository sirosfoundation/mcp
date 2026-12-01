-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree.StatTree

/-!
# P5.9 Non-vacuity: the multi-round privacy hypotheses at `μ = 2`

`toyRP g`: two sequential Schnorr rounds on one witness `w` of `w • g = s`, as a `RoundProver 2`:
round `r` commits `r_r • g` for a uniform nonce `r_r`, its transcript so far (`toyXs`) is
`(a₀, 0, 0)` in round `0` and `(a₀, c₀, a₁)` in round `1`, the response is
`(r₀ + c₀·w, r₁ + c₁·w)`, one attempt. Its round inputs are `toyHin r s x = (r, s, x)`.
* `toyRP_sim`: for each challenge vector the attempt is the simulator's (`toySim`: uniform `z`,
  commitments `z_r • g − c_r • s`), a shift of the uniform nonces; so `WIPerChallengeT`
  (`toyRP_wi`) and `WIPerChallengeStatT 0` (`toyRP_wiStat`) hold, for any `g` (witnesses need not
  be unique);
* `toyRP_pred`: `RoundPredictable` with `β r = 1/|F|` when `g ≠ 0`;
* `toyHin_inj`: the round inputs are jointly injective;
* `toyRP_priv`, `toyRP_stat`: the conclusions of `privOfChallengeTree` for it.
-/

open OracleComp OracleSpec ENNReal

namespace Socket.Toy

/-- An event that fails after every first draw outside `q` is at most as likely as `q`. -/
theorem prEvent_le_of_first {α β : Type} (mx : ProbComp α) (K : α → ProbComp β) (E : β → Prop)
    (q : α → Prop) (hK : ∀ a, ¬ q a → ∀ y ∈ support (K a), ¬ E y) :
    Pr{let y ← mx >>= K}[E y] ≤ Pr{let a ← mx}[q a] :=
  (prEvent_bind_le_prEvent_mul_of_forall_le mx K q E (ε := 1) (fun _ _ => prEvent_le_one _)
    fun a ha => (prEvent_eq_zero_iff _ _).2 (hK a ha)).trans (le_of_eq (mul_one _))

variable {F G : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
  [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Two sequential Schnorr rounds on one witness, one attempt. -/
def toyRP (g : G) : RoundProver 2 G F (fun _ => G × F × G) F (F × F)
    (((r : Fin 2) → (G × F × G) × F) × (F × F)) where
  St := F × F × F × F
  init _ _ := pure (0, 0, 0, 0)
  msg r _ _ st := if r = 0 then (fun u : F => ((u • g, (0 : F), (0 : G)), (u, st.2))) <$> ($ᵗ F)
    else (fun u : F => ((st.1 • g, st.2.1, u • g), (st.1, st.2.1, u, st.2.2.2))) <$> ($ᵗ F)
  recv r st c := if r = 0 then (st.1, c, st.2.2) else (st.1, st.2.1, st.2.2.1, c)
  resp _ w st := pure (some (st.1 + st.2.1 * w, st.2.2.1 + st.2.2.2 * w))
  tries := 1
  toProof tr z := (tr, z)

/-- The round inputs: the round, the statement, the transcript so far. -/
def toyHin (r : Fin 2) (s : G) (x : G × F × G) : Fin 2 × G × (G × F × G) := (r, s, x)

/-- Round `r`'s transcript so far, from the two nonces. -/
def toyXs (g : G) (c₀ r₀ r₁ : F) : (r : Fin 2) → G × F × G :=
  Fin.cons (r₀ • g, 0, 0) (Fin.cons (r₀ • g, c₀, r₁ • g) fun i => i.elim0)

/-- The simulated attempt at challenges `c₀, c₁`, from the statement and uniform `z₀, z₁`. -/
def toySim (g s : G) (c₀ c₁ z₀ z₁ : F) : ((r : Fin 2) → G × F × G) × Option (F × F) :=
  (Fin.cons (z₀ • g - c₀ • s, 0, 0) (Fin.cons (z₀ • g - c₀ • s, c₀, z₁ • g - c₁ • s)
    fun i => i.elim0), some (z₀, z₁))

omit [Fintype F] [DecidableEq F] [DecidableEq G] in
theorem toyRP_attempt (g : G) (s : G) (w : F) (c : Fin 2 → F) : (toyRP g).attemptAt s w c =
    ($ᵗ F) >>= fun r₀ => ($ᵗ F) >>= fun r₁ =>
      pure (toyXs g (c 0) r₀ r₁, some (r₀ + c 0 * w, r₁ + c 1 * w)) := by
  unfold RoundProver.attemptAt
  simp only [seqDep, StateT.run_bind, StateT.run_mk, StateT.run_pure, bind_assoc, pure_bind]
  simp only [toyRP, Fin.succ_ne_zero, ↓reduceIte, bind_map_left, pure_bind]
  rfl

omit [Fintype F] [DecidableEq F] [DecidableEq G] in
/-- **For each challenge vector, the attempt is the simulator's.** -/
theorem toyRP_sim (g s : G) (w : F) (hw : w • g = s) (c : Fin 2 → F) :
    (toyRP g).attemptAt s w c =ᵈ
      (($ᵗ F) >>= fun z₀ => ($ᵗ F) >>= fun z₁ => pure (toySim g s (c 0) (c 1) z₀ z₁)) := by
  have hb : ∀ a : F, Function.Bijective (fun r : F => r + a) :=
    fun a => (Equiv.addRight a).bijective
  have e : (toyRP g).attemptAt s w c = ((fun r => r + c 0 * w) <$> ($ᵗ F)) >>= fun z₀ =>
      ((fun r => r + c 1 * w) <$> ($ᵗ F)) >>= fun z₁ =>
        pure (toySim g s (c 0) (c 1) z₀ z₁) := by
    rw [toyRP_attempt]
    simp only [bind_map_left]
    refine bind_congr fun r₀ => bind_congr fun r₁ => ?_
    simp only [toySim, toyXs, ← hw, add_smul, mul_smul, add_sub_cancel_right]
  rw [e]
  exact (EvalDistEq.bind_left (SampleableType.map_uniformSample_evalDistEq_of_bijective (hb _)) _).trans
    (EvalDistEq.bind_right _ fun z₀ =>
      EvalDistEq.bind_left (SampleableType.map_uniformSample_evalDistEq_of_bijective (hb _)) _)

omit [Fintype F] [DecidableEq F] in
/-- **Witness indistinguishability for each challenge vector.** -/
theorem toyRP_wi (g : G) : (toyRP (F := F) g).WIPerChallengeT (fun s w => decide (w • g = s)) :=
  fun s w w' hw hw' c => (toyRP_sim g s w (by simpa using hw) c).trans
    (toyRP_sim g s w' (by simpa using hw') c).symm

omit [Fintype F] [DecidableEq F] in
theorem toyRP_wiStat (g : G) : (toyRP (F := F) g).WIPerChallengeStatT (fun s w => decide (w • g = s)) 0 :=
  fun s w w' hw hw' c => by
    let : MeasurableSpace (((r : Fin 2) → G × F × G) × Option (F × F)) := ⊤
    rw [measureETVDist_congr (toyRP_wi g s w w' hw hw' c) EvalDistEq.rfl, measureETVDist_self]

omit [DecidableEq F] [DecidableEq G] in
theorem prEvent_smul_le (g : G) (hg : g ≠ 0) (x : G) :
    Pr{let a ← ($ᵗ F : ProbComp F)}[a • g = x] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  by_cases hx : ∃ b : F, b • g = x
  · obtain ⟨b, rfl⟩ := hx
    rw [← SampleableType.prEvent_uniformSample_eq_singleton b]
    exact le_of_eq (prEvent_congr _ _ _ fun a => ⟨fun h => smul_left_injective F hg h,
      fun h => h ▸ rfl⟩)
  · push Not at hx
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun a => hx a) zero_le

omit [DecidableEq F] in
/-- **Every round's transcript is unpredictable**: `β r = 1/|F|` for `g ≠ 0`. -/
theorem toyRP_pred (g : G) (hg : g ≠ 0) : (toyRP (F := F) g).RoundPredictable
    (fun s w => decide (w • g = s)) (fun _ => (Fintype.card F : ℝ≥0∞)⁻¹) := by
  intro s w _ c r x
  rw [toyRP_attempt]
  refine Fin.cases ?_ (fun i => ?_) r
  · refine (prEvent_le_of_first _ _ _ (fun r₀ => r₀ • g = x.1) fun r₀ h₀ y hy hyx => h₀ ?_).trans
      (prEvent_smul_le g hg _)
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨r₁, -, rfl⟩ := hy
    rw [← hyx]
    rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine prEvent_bind_le_of_forall_le _ _ _ fun r₀ => ?_
    refine (prEvent_le_of_first _ _ _ (fun r₁ => r₁ • g = x.2.2) fun r₁ h₁ y hy hyx =>
      h₁ ?_).trans (prEvent_smul_le g hg _)
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rw [← hyx]
    rfl

omit [Field F] [Fintype F] [SampleableType F] [DecidableEq F] [AddCommGroup G] [Module F G]
  [DecidableEq G] in
/-- **The round inputs are jointly injective.** -/
theorem toyHin_inj (s : G) :
    Function.Injective (fun p : (_ : Fin 2) × (G × F × G) => toyHin p.1 s p.2) := by
  rintro ⟨_, x⟩ ⟨_, x'⟩ h
  simp only [toyHin, Prod.mk.injEq] at h
  obtain ⟨rfl, -, rfl⟩ := h
  rfl

omit [Fintype F] in
/-- The perfect half of `privOfChallengeTree` for the toy. -/
theorem toyRP_priv (g : G) :
    PrivPerfect (fun s (w : F) => decide (w • g = s) = true) ((toyRP (F := F) g).prove toyHin) :=
  (privOfChallengeTree (toyRP (F := F) g) toyHin _).1 (toyRP_wi g)

/-- The statistical half of `privOfChallengeTree` for the toy (`δ = 0`, `β r = 1/|F|`). -/
theorem toyRP_stat (g : G) (hg : g ≠ 0) :
    PrivStat (fun s (w : F) => decide (w • g = s) = true) ((toyRP (F := F) g).prove toyHin)
      ((toyRP (F := F) g).tries * 0 + (toyRP (F := F) g).tries * (toyRP (F := F) g).tries * ((2 : ℕ) : ℝ≥0∞) *
        ∑ _r : Fin 2, (Fintype.card F : ℝ≥0∞)⁻¹)
      ((toyRP (F := F) g).tries * ∑ _r : Fin 2, (Fintype.card F : ℝ≥0∞)⁻¹) :=
  (privOfChallengeTree (toyRP (F := F) g) toyHin _).2 toyHin_inj 0 _ (toyRP_wiStat g) (toyRP_pred g hg)

end Socket.Toy
