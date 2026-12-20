-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateProfileRawZK
import Socket.Proofs.Priv.UniformCoordinates

/-! # The failure rate of a fresh honest BBS attempt -/

open OracleComp OracleSpec ENNReal

namespace Socket.BbsDate

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u : ℕ} [SampleableType F] [SampleableType (Nonzero G)]

/-- One index per serialized response scalar, including the opening response. -/
abbrev ResponseIndex (u : ℕ) := Unit ⊕ Unit ⊕ Unit ⊕ Fin (u + 1) ⊕ Unit

def responseTuple : Scalars F u ≃ (ResponseIndex u → F) where
  toFun z
    | .inl _ => z.e
    | .inr (.inl _) => z.r₁
    | .inr (.inr (.inl _)) => z.r₃
    | .inr (.inr (.inr (.inl j))) => z.m j
    | .inr (.inr (.inr (.inr _))) => z.s
  invFun v :=
    ⟨v (.inl ()), v (.inr (.inl ())), v (.inr (.inr (.inl ()))),
      (fun j => v (.inr (.inr (.inr (.inl j))))), v (.inr (.inr (.inr (.inr ()))) )⟩
  left_inv := by rintro ⟨_, _, _, _, _⟩; rfl
  right_inv := by
    intro v
    funext j
    rcases j with ⟨⟩ | ⟨⟩ | ⟨⟩ | j | ⟨⟩ <;> rfl

theorem responseIndex_card (u : ℕ) : Fintype.card (ResponseIndex u) = u + 5 := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

private theorem sampledResponse_zero (j : ResponseIndex u) :
    Pr{let z ← $ᵗ Scalars F u}[responseTuple z j = 0] = (Nat.card F : ℝ≥0∞)⁻¹ := by
  have tr := (SampleableType.prEvent_uniformSample_equiv (responseTuple (F := F) (u := u)).symm
    (fun z => responseTuple z j = 0)).symm
  simp only [Equiv.apply_symm_apply] at tr
  have h := (uniformCoordinate (A := F) j).prEvent_eq (· = 0)
  rw [prEvent_map] at h
  exact tr.trans (h.trans (SampleableType.prEvent_uniformSample_eq_singleton_natCard 0))

omit [SampleableType F] [SampleableType (Nonzero G)] in
private theorem abortForcesZero (s : Statement F G G₂ u) (x : F) (hx : x ≠ 0) (hC : s.C ≠ 0)
    (c : F) (v : Transcript F G u) (h : acceptedTranscript c (observe s x c v) = none) :
    c = 0 ∨ ∃ i, responseTuple v.2 i = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨hc, hresp⟩ := hn
  have hB : x • v.1.1.val ≠ 0 := smul_ne_zero hx v.1.1.property
  have ha : Accepts s (recoverFirst s v.1.1.val (x • v.1.1.val) v.1.2.val c v.2) c v.2 :=
    ⟨v.1.1.property, hB, v.1.2.property, hC, hc, hresp (.inl ()),
      hresp (.inr (.inl ())), hresp (.inr (.inr (.inl ()))),
      fun j => hresp (.inr (.inr (.inr (.inl j)))), hresp (.inr (.inr (.inr (.inr ()))))⟩
  simp [acceptedTranscript, observe, finalize, ha] at h

/-- After pre-challenge success, a fresh challenge and response abort with probability at most
one zero-challenge term and one term for each serialized response coordinate. -/
theorem simulate_abort_le (s : Statement F G G₂ u) (x : F) (hx : x ≠ 0) (hC : s.C ≠ 0) :
    Pr{let b ← simulate s x}[b = none] ≤ ((u + 6 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ := by
  let T := Transcript F G u
  let m : ProbComp (F × T) := $ᵗ (F × T)
  let f : F × T → Option (First G × F × Scalars F u) :=
    fun p => acceptedTranscript p.1 (observe s x p.1 p.2)
  have hc : simulate s x =ᵈ f <$> m := by
    have pair : (($ᵗ F) >>= fun c => ($ᵗ T) >>= fun z => pure (c, z)) =ᵈ m :=
      SampleableType.evalDistEq_uniformSample_pair_of_bijective (f := Prod.mk) Function.bijective_id
    simpa only [simulate, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, f]
      using EvalDistEq.map pair f
  rw [hc.prEvent_eq (· = none), prEvent_map]
  refine (prEvent_mono m _ (fun p => p.1 = 0 ∨ ∃ j, responseTuple p.2.2 j = 0)
    fun p h => abortForcesZero s x hx hC p.1 p.2 h).trans ?_
  have hfirst : Pr{let p ← m}[p.1 = 0] = (Nat.card F : ℝ≥0∞)⁻¹ := by
    have h := (uniformFst (A := F) (B := T)).prEvent_eq (· = 0)
    rw [prEvent_map] at h
    exact h.trans (SampleableType.prEvent_uniformSample_eq_singleton_natCard 0)
  have masks : ((fun p : F × T => p.2.2) <$> m) =ᵈ ($ᵗ Scalars F u : ProbComp (Scalars F u)) := by
    rw [show (fun p : F × T => p.2.2) = Prod.snd ∘ Prod.snd by rfl, comp_map]
    exact (EvalDistEq.map (uniformSnd (A := F) (B := T)) Prod.snd).trans uniformSnd
  have heach (j : ResponseIndex u) :
      Pr{let p ← m}[responseTuple p.2.2 j = 0] ≤ (Nat.card F : ℝ≥0∞)⁻¹ := by
    have h := masks.prEvent_eq (fun z => responseTuple z j = 0)
    rw [prEvent_map] at h
    exact h.le.trans (sampledResponse_zero j).le
  refine (prEvent_or_le m _ _).trans ?_
  rw [hfirst]
  refine (add_le_add le_rfl (prEvent_exists_le_card_mul m _ heach)).trans ?_
  rw [responseIndex_card, show u + 6 = 1 + (u + 5) by omega]
  simp [Nat.cast_add, add_mul]

variable [SampleableType (Nonzero F)]

/-- One honest attempt with uncached challenge has abort rate at most the pre-challenge
failure plus the fresh-challenge and response-zero terms. -/
theorem rawHonestExecution_abort_le (s : Statement F G G₂ u) (w : Witness F G u) (hw : Related s w) :
    Pr{let b ← rawHonestExecution s w}[b = none] ≤
      ((u + 8 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ := by
  rw [(rawHonestExecution_eq_simulateRaw s w hw w.x hw.key_eq).prEvent_eq (· = none)]
  unfold simulateRaw
  rw [prEvent_bind_eq_sum_fintype, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true, prEvent_pure, mul_one]
  rw [← preFailure]
  calc
    _ = preFailure F + (Pr{let b ← preCheck (F := F)}[b = true]) *
        (Pr{let b ← simulate s w.x}[b = none]) := add_comm _ _
    _ ≤ preFailure F + Pr{let b ← simulate s w.x}[b = none] := by
      exact add_le_add le_rfl (mul_le_of_le_one_left' (prEvent_le_one _))
    _ ≤ 2 * (Nat.card F : ℝ≥0∞)⁻¹ + ((u + 6 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ :=
      add_le_add preFailure_le (simulate_abort_le s w.x hw.x_nonzero hw.commitment_nonzero)
    _ = _ := by
      rw [← add_mul, show u + 8 = 2 + (u + 6) by omega]
      simp only [Nat.cast_add, Nat.cast_ofNat]

end Socket.BbsDate
