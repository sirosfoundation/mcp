-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateEarlyReturn
/-! # The short-circuiting holder on the profile's scalar tape -/
open OracleComp OracleSpec ENNReal
namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [DecidableEq G] [SampleableType F] [DecidableEq (Address F G G₂ u n)]
local notation "H" => Address F G G₂ u n
local notation "Out" => Output F G u n

open Classical in
noncomputable def earlyFromTape (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    (t : HolderTape F u n) : HolderComp F G G₂ u n (Option Out) := do
  let C := cred.core.msg P.core.index • P.core.Y₀ + t.1 • P.core.Y₁
  if hC : C ≠ 0 then
    let p : Nonzero G := ⟨C,hC⟩
    let some b ← coreFromTape (n := n) (P.core.withCommitment p) (cred.core.withOpening t.1) t.2.1 | pure none
    let d ← dateFromTape (rangeStmt P p) ⟨cred.bits, t.1⟩ t.2.2
    pure (d.map fun π => (p,b,π))
  else pure none

theorem earlyFromTape_equiv (P : Parameters F G G₂ u n) (cred : Credential F G u n) (t : HolderTape F u n) :
    OracleObservation.Equivalent (earlyFromTape P cred t) (holderFromTape P cred t) := by
  classical
  by_cases h : cred.core.msg P.core.index • P.core.Y₀ + t.1 • P.core.Y₁ ≠ 0
  · simp only [earlyFromTape, holderFromTape, dite_eq_left h, holderAtFromTape]
    refine OracleObservation.bind (fun _ _ => EvalDistEq.rfl) fun b => ?_
    cases b with
    | none =>
      intro k c
      simp only [pure_bind, bind_assoc]
      exact (OracleObservation.discard _ (k none) c).symm
    | some b =>
      intro k c
      simp only [bind_assoc, pure_bind]
      have pair (p : Nonzero G) (d : Option (DateRange.Proof F G n)) : d.map (fun π => (p,b,π)) =
          (do let b' ← some b; let d' ← d; pure (p,b',d')) := by cases d <;> rfl
      simp_rw [pair]
      rfl
  · simp only [earlyFromTape, holderFromTape, dite_eq_right h]
    exact fun _ _ => EvalDistEq.rfl

/-- All potential coins may be reserved up front. Only the hash queries
on the selected path take place. An identity commitment fails before BBS. -/
noncomputable def wordHolder (early : Bool) (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    {r : ℕ} [NeZero r] (codec : Fin r ≃ F) (draw : ProbComp (Fin r)) : HolderComp F G G₂ u n (Option Out) := do
  let w ← liftComp (OracleComp.replicate (scalarBudget u n) draw) (unifSpec + (H →ₒ F))
  let t := decodeHolderTape codec w
  if early then earlyFromTape P cred t else holderFromTape P cred t

theorem wordHolder_early_equiv (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    {r : ℕ} [NeZero r] (codec : Fin r ≃ F) (draw : ProbComp (Fin r)) :
    OracleObservation.Equivalent (wordHolder true P cred codec draw) (wordHolder false P cred codec draw) := by
  unfold wordHolder
  refine OracleObservation.bind (fun _ _ => EvalDistEq.rfl) fun w => ?_
  exact earlyFromTape_equiv P cred (decodeHolderTape codec w)

theorem wordHolder_eager_run (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    {r : ℕ} [NeZero r] (codec : Fin r ≃ F) (draw : ProbComp (Fin r)) (σ : Cache H F) :
    (simulateQ roImpl (wordHolder false P cred codec draw)).run σ = holderWordRun P cred codec draw σ := by
  simp only [wordHolder, Bool.false_eq_true, ite_false, simulateQ_bind, StateT.run_bind, roImpl_liftComp,
    bind_map_left, holderWordRun]

private theorem failureEvent {Key Val A : Type} [DecidableEq Key] [SampleableType Val]
    (p : OracleObservation.Program Key Val (Option A)) (σ : Cache Key Val) :
    Pr{let b ← OracleObservation.output (p >>= fun x => pure x.isNone) σ}[b = true] =
      Pr{let z ← ((simulateQ roImpl p).run σ)}[z.1 = none] := by
  simp [OracleObservation.output,
    prEvent_eq_tsum_ite, Option.isNone_iff_eq_none]

set_option exponentiation.threshold 512 in
theorem early48octets_fresh_abort_le [SampleableType (Nonzero F)] [SampleableType (Nonzero G)]
    (P : Parameters F G G₂ u n) (cred : Credential F G u n) (hw : ValidCredential P cred)
    {r : ℕ} [NeZero r] (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F) :
    Pr{let z ← ((simulateQ roImpl (wordHolder true P cred codec (wordResidue <$> ($ᵗ Fin (2 ^ 384))))).run
      (fun _ => none))}[z.1 = none] ≤ ((u + 9 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ +
        scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  let draw : ProbComp (Fin r) := wordResidue <$> ($ᵗ Fin (2 ^ 384))
  have he := (wordHolder_early_equiv P cred codec draw (fun x => pure x.isNone) (fun _ => none)).prEvent_eq (· = true)
  rw [failureEvent, failureEvent, wordHolder_eager_run] at he
  exact he.le.trans (holder48octets_fresh_abort_le P cred hw hr codec)

end Socket.BbsDate.Profile
