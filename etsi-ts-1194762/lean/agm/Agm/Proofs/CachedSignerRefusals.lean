-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.ZeroSigningScalar
import Agm.Proofs.KeyedPresentation

/-! # The loss from dropping zero signing responses -/
namespace Agm.Bbs

open OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {F G Out : Type} [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F]
variable (ip : IssuerParams F) (gv : Nat → G) (x : F)

/-- Return a refusal if a successful cached response carries scalar zero. -/
def dropZero (ans : Option (G × F)) : Option (G × F) :=
  ans.bind (fun ae => if ae.2 = 0 then none else some ae)

/-- Keep the cached draw even when the response is refused. -/
noncomputable def refuseZeroSigner : QueryImpl (signSpec F G) (StateT (ScalarTable F) ProbComp) :=
  fun m => dropZero <$> signImpl ip gv x m

private def reply (ip : IssuerParams F) (gv : Nat → G) (x : F) (m : List F) (e : F) : Option (G × F) :=
  if x + e = 0 then none else some ((x + e)⁻¹ • issuerB ip gv m, e)

omit [SampleableType F] in
private theorem dropZero_reply (m : List F) (e : F) (he : e ≠ 0) :
    dropZero (reply ip gv x m e) = reply ip gv x m e := by
  by_cases hd : x + e = 0 <;> simp [reply, hd, dropZero, he]

omit [SampleableType F] in
private theorem update_noZero (st : ScalarTable F) (m : List F) (e : F)
    (safe : ¬ HasZero st) (he : e ≠ 0) : ¬ HasZero (Function.update st m (some e)) := by
  rintro ⟨a, ha⟩
  by_cases h : a = m
  · subst a
    exact he (by simpa using ha)
  · exact safe ⟨a, by simpa [Function.update_of_ne h] using ha⟩

variable [Fintype F]

/-- Rejecting zero signing scalars changes any caller's output event by at most
one uniform-zero probability per adaptive signing request. The cached scalar
remains present even on a refusal or a repeat. -/
theorem cachedRefusal_lossFrom (p : OracleComp (unifSpec + signSpec F G) Out) (bound : Nat)
    (budget : IsQueryBoundP p (fun t => t.isRight = true) bound) (win : Out → Prop)
    (st : ScalarTable F) (safe : ¬ HasZero st) :
    Pr{let z ← (simulateQ (signingWithCoins (refuseZeroSigner ip gv x)) p).run st}[win z.1] ≤
      Pr{let z ← (simulateQ (signingWithCoins (signImpl ip gv x)) p).run st}[win z.1] +
      (bound : ℝ≥0∞) / Fintype.card F := by
  induction p using OracleComp.inductionOn generalizing bound st with
  | pure _ => simp
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    obtain ⟨pos, cont⟩ := budget
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with n | m
    · rw [show (signingWithCoins (refuseZeroSigner ip gv x) (.inl n)).run st =
          ((fun (a : Fin (n + 1)) => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) from rfl,
        show (signingWithCoins (signImpl ip gv x) (.inl n)).run st =
          ((fun (a : Fin (n + 1)) => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) from rfl]
      erw [bind_map_left, bind_map_left]
      simp only [prEvent_norm]
      exact Agm.prEvent_bind_le_add_const _ _ _ _ (fun a => by
        simpa only [prEvent_norm] using ih a bound (by simpa using cont a) st safe)
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (by simpa using pos))
      let sample : ProbComp F := match st m with
        | none => $ᵗ F
        | some e => pure e
      let newState := fun e => Function.update st m (some e)
      have normal : (signingWithCoins (signImpl ip gv x) (.inr m)).run st =
          (sample >>= fun e => pure (reply ip gv x m e, newState e)) := by
        change (signImpl ip gv x m).run st = _
        rw [signImpl_run]
        cases hs : st m <;> simp [sample, newState, reply, hs]
      have refused : (signingWithCoins (refuseZeroSigner ip gv x) (.inr m)).run st =
          (fun (q : Option (G × F) × ScalarTable F) => (dropZero q.1, q.2)) <$>
            (sample >>= fun e => pure (reply ip gv x m e, newState e)) := by
        change ((dropZero <$> signImpl ip gv x m).run st) = _
        rw [StateT.run_map]
        exact congrArg (fun pc => (fun q => (dropZero q.1, q.2)) <$> pc) normal
      rw [normal, refused]
      simp only [bind_map_left, prEvent_norm]
      have hz : Pr{let a ← sample}[a = 0] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
        unfold sample
        cases h : st m with
        | none => exact (SampleableType.prEvent_uniformSample_eq_singleton (0 : F)).le
        | some e =>
          have he : e ≠ 0 := fun he => safe ⟨m, he ▸ h⟩
          simp [he]
      let ideal : F → ProbComp Prop := fun e => (fun z => win z.1) <$>
        (simulateQ (signingWithCoins (signImpl ip gv x)) (next (reply ip gv x m e))).run (newState e)
      refine (Agm.prEvent_bind_le_add3 sample _ ideal (fun a => pure (a = 0))
        (fun _ => pure False) ((b : ℝ≥0∞) / Fintype.card F) (fun e => ?_)).trans ?_
      · by_cases he : e = 0
        · apply (prEvent_le_one _).trans
          simp only [he, prEvent_pure_prop, ite_true, ite_false, add_zero]
          exact (le_add_self).trans le_self_add
        · simp only [he, prEvent_pure_prop, ite_false, add_zero, dropZero_reply ip gv x m e he]
          simpa only [prEvent_norm, ideal] using ih (reply ip gv x m e) b (by simpa using cont (reply ip gv x m e))
            (newState e) (update_noZero st m e safe he)
      · simp only [prEvent_norm, bind_pure_comp, ideal]
        have hfalse : Pr{let _ ← sample}[False] = 0 :=
          prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ h => h)
        rw [hfalse, add_zero]
        refine (add_le_add (add_le_add le_rfl hz) le_rfl).trans_eq ?_
        rw [Nat.cast_add, Nat.cast_one, ENNReal.add_div, one_div]
        ac_rfl

/-- Starting with the empty cache removes the pointwise invariant premise. -/
theorem cachedRefusal_loss (p : OracleComp (unifSpec + signSpec F G) Out) (bound : Nat)
    (budget : IsQueryBoundP p (fun t => t.isRight = true) bound) (win : Out → Prop) :
    Pr{let z ← (simulateQ (signingWithCoins (refuseZeroSigner ip gv x)) p).run (fun _ => none)}[win z.1] ≤
      Pr{let z ← (simulateQ (signingWithCoins (signImpl ip gv x)) p).run (fun _ => none)}[win z.1] +
      (bound : ℝ≥0∞) / Fintype.card F :=
  cachedRefusal_lossFrom ip gv x p bound budget win _ (by simp [HasZero])

end Agm.Bbs
