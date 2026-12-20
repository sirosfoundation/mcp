-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BeforeChallenge
import Socket.Proofs.Priv.Stat

/-! # The loss from conditioning away a pre-challenge failure -/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

/-- A common draw followed by uniformly close continuations preserves that bound. -/
theorem tv_bind_discrete_le {A B : Type} (mx : ProbComp A) (f g : A → ProbComp B) (ε : ℝ≥0∞)
    (h : ∀ a, letI : MeasurableSpace B := ⊤
      measureETVDist (f a) (g a) ≤ ε) :
    letI : MeasurableSpace B := ⊤
    measureETVDist (mx >>= f) (mx >>= g) ≤ ε := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete Measurable.of_discrete
    (fun _ => ε) (ae_of_all _ h)).trans ?_
  rw [lintegral_const]
  exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

variable {H Chal Stmt Wit Commit State Resp Proof : Type} [DecidableEq H] [SampleableType Chal]
  {relB : Stmt → Wit → Bool}

/-- Retaining the pre-challenge check changes the proof and cache law by at most one failure
probability per attempt, from any initial cache. -/
theorem fsRunPrepared_gate_tv (ep : EntryProver Stmt Wit Commit State Chal Resp Proof relB)
    (pre : ProbComp Bool) (hashIn : Stmt → Commit → H) (s : Stmt) (w : Wit)
    (n : ℕ) (σ : Cache H Chal) :
    letI : MeasurableSpace (Option Proof × Cache H Chal) := ⊤
    measureETVDist
      ((simulateQ roImpl (ep.fsRunPrepared (ep.gatedCommit pre) hashIn s w n)).run σ)
      ((simulateQ roImpl (ep.fsRun hashIn s w n)).run σ) ≤
      n * Pr{let b ← pre}[b = false] := by
  let : MeasurableSpace (Option Proof × Cache H Chal) := ⊤
  rw [← fsRunPrepared_always_eq ep hashIn s w n σ]
  let ε := Pr{let b ← pre}[b = false]
  change _ ≤ (n : ℝ≥0∞) * ε
  induction n generalizing σ with
  | zero => simp [EntryProver.fsRunPrepared, measureETVDist_self]
  | succ n ih =>
    let Out := Option Proof × Cache H Chal
    let gatedTail (τ : Cache H Chal) : ProbComp Out :=
      (simulateQ roImpl (ep.fsRunPrepared (ep.gatedCommit pre) hashIn s w n)).run τ
    let alwaysTail (τ : Cache H Chal) : ProbComp Out :=
      (simulateQ roImpl (ep.fsRunPrepared (fun s w => some <$> ep.ids.commit s w) hashIn s w n)).run τ
    let K (tail : Cache H Chal → ProbComp Out) (x : Commit × State) : ProbComp Out := do
      let y ← (roStep (hashIn s x.1)).run σ
      let oz ← ep.ids.respond s w x.2 y.1
      match oz with
      | some z => pure (some (ep.toProof x.1 y.1 z), y.2)
      | none => tail y.2
    let f : Bool → ProbComp Out := fun ok =>
      if ok then ep.ids.commit s w >>= K gatedTail else gatedTail σ
    let g : Bool → ProbComp Out := fun _ => ep.ids.commit s w >>= K alwaysTail
    have e₁ : (simulateQ roImpl (ep.fsRunPrepared (ep.gatedCommit pre) hashIn s w (n + 1))).run σ =
        pre >>= f := by
      rw [run_fsRunPrepared_succ]
      simp only [EntryProver.gatedCommit, bind_assoc]
      refine bind_congr fun ok => ?_
      cases ok <;> simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_map_left, f, K,
        gatedTail]
      rfl
    have e₂ : (simulateQ roImpl (ep.fsRunPrepared (fun s w => some <$> ep.ids.commit s w)
        hashIn s w (n + 1))).run σ =ᵈ pre >>= g := by
      rw [run_fsRunPrepared_succ, bind_map_left]
      exact (EvalDistEq.bind_const pre (ep.ids.commit s w >>= K alwaysTail)).symm
    rw [e₁, measureETVDist_congr EvalDistEq.rfl e₂]
    let : MeasurableSpace Bool := ⊤
    let bad : Set Bool := {b | b = false}
    refine (measureETVDist_bind_bind_le_of_bad pre f g Measurable.of_discrete Measurable.of_discrete
      (bad := bad) MeasurableSet.of_discrete (n * ε) (ae_of_all _ fun b hb => ?_)).trans ?_
    · have h : b = true := by cases b <;> simp_all [bad]
      subst b
      change measureETVDist (ep.ids.commit s w >>= K gatedTail) (ep.ids.commit s w >>= K alwaysTail) ≤ _
      refine tv_bind_discrete_le _ _ _ _ fun x => tv_bind_discrete_le _ _ _ _ fun y =>
        tv_bind_discrete_le _ _ _ _ fun oz => ?_
      cases oz
      · exact ih y.2
      · simp [measureETVDist_self]
    · have ebad : 𝒟[pre] bad = ε := by
        exact (prEvent_eq_evalDist pre (· = false) Measurable.of_discrete).symm
      rw [ebad, Nat.cast_succ, add_mul, one_mul, add_comm ε]
      refine add_le_add (mul_le_of_le_one_right' ?_) le_rfl
      exact (measure_mono (Set.subset_univ _)).trans (evalDist_apply_univ_le_one _)

end Socket
