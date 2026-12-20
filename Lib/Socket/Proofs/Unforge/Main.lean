-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.Bound

/-!
# P1.22 (U) Unforgeability

`unforge : unforgeStatement X …`. Over the key and phase 1 (and the nonce), `phase2_le` bounds the
game by three terms; averaging them:

* `stepA`: `adv(game) ≤ Pr[badExp] + d(q₂+P+1)ℓ/N + Pr[fullExtract is good]`;
* `stepB`: a good extraction wins one named reduction (`win_cases`; every logged vector was
  accepted by the issuer, `phase1_inv`), so `Pr[fullExtract is good] ≤ Σ adv` (union bound and
  `adv_forge`, `adv_key`, `adv_rel`, `adv_coll`, `adv_brk`);
* `stepC`: `Pr[badExp] ≤ q₁·(Σ_i ν_i)/|Nonce|` (`phase1_inv`, `prEvent_nonceHit_le`).
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

open Star

theorem prEvent_bind_le_add3 {α β γ δ' : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (h : α → ProbComp δ') (p : β → Prop) (q : γ → Prop) (r : δ' → Prop)
    (c : ℝ≥0∞) (H : ∀ a ∈ support mx,
      Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[q y] + c + Pr{let y ← h a}[r y]) :
    Pr{let y ← mx >>= f}[p y] ≤ Pr{let y ← mx >>= g}[q y] + c + Pr{let y ← mx >>= h}[r y] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete,
    prEvent_bind_eq_lintegral_of_discrete]
  calc _ ≤ ∫⁻ a, (Pr{let y ← g a}[q y] + c + Pr{let y ← h a}[r y]) ∂𝒟[mx] :=
        lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ H)
    _ = (∫⁻ a, Pr{let y ← g a}[q y] ∂𝒟[mx]) + c * 𝒟[mx] Set.univ +
          ∫⁻ a, Pr{let y ← h a}[r y] ∂𝒟[mx] := by
        rw [lintegral_add_right _ Measurable.of_discrete,
          lintegral_add_right _ Measurable.of_discrete, lintegral_const]
    _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one mx)

theorem prEvent_bind_le_of_support {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (q : β → Prop) {ε : ℝ≥0∞} (h : ∀ a ∈ support mx, Pr{let y ← f a}[q y] ≤ ε) :
    Pr{let y ← mx >>= f}[q y] ≤ ε := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete]
  calc _ ≤ ∫⁻ _, ε ∂𝒟[mx] := lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ h)
    _ = ε * 𝒟[mx] Set.univ := lintegral_const ε
    _ ≤ ε := mul_le_of_le_one_right' (evalDist_apply_univ_le_one mx)

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P : ℕ}
  {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

open Classical in
/-- The nonce is bound by the statement of a hash input cached in phase 1. -/
noncomputable def badExp (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) : ProbComp Bool := do
  let k ← I.keyGen
  let (_, σ, _) ← (simulateQ (phase1Impl (gameIssue enc issOK k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  pure (decide (NonceHit S binds σ n))

open Classical in
/-- **Averaging the bound for one phase 1 and one nonce.** -/
theorem stepA (X : PairSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop) (disclosed : Out → List (Fin L × Msg))
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (unforgeExp X enc issOK binds disclosed A) ≤
      Pr{let b ← badExp (S := S) enc issOK binds A}[b = true] +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        Pr{let z ← fullExtract X enc issOK A q₂}[GoodE X enc disclosed z.1 z.2.1 z.2.2] := by
  unfold adv unforgeExp badExp fullExtract
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun k _ => ?_
  unfold selfExtractK
  rw [bind_assoc]
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun x _ => ?_
  obtain ⟨st, σ, log⟩ := x
  dsimp only
  rw [bind_assoc]
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun n _ => ?_
  simp only [bind_assoc, pure_bind]
  refine le_trans (le_of_eq ?_) (phase2_le X enc binds disclosed hd hκ A q₂ hq₂ k st σ log n)
  unfold game2
  refine congrArg _ ?_
  rw [map_bind, map_bind]
  refine bind_congr fun y => ?_
  obtain ⟨o, c⟩ := y
  dsimp only
  rw [map_bind, map_bind]
  refine bind_congr fun y => ?_
  obtain ⟨ω, c'⟩ := y
  simp [WinW]

/-- Every logged vector of an extraction was accepted by the issuer. -/
theorem fullExtract_log (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ q₂ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (z : I.K × List (Fin L → Msg) × ExtOut Out Proof)
    (hz : z ∈ support (fullExtract X enc issOK A q₂)) :
    ∀ M ∈ z.2.1, issOK M := by
  unfold fullExtract selfExtractK at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨k, -, w, ⟨x, hx, hw⟩, rfl⟩ := hz
  obtain ⟨st, σ, log⟩ := x
  obtain ⟨n, -, r, -, rfl⟩ := hw
  obtain ⟨-, hlog⟩ := phase1_inv _ _ q₁
    ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ _))
    _ _ [] (by simp) _ hx
  intro M hM
  rcases hlog M hM with h | h
  · simp at h
  · by_contra hn
    simp [gameIssue, hn] at h

end Socket
