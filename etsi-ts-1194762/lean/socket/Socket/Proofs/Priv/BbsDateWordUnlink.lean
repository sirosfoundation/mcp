-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateWordPrivacy

/-! # Adaptive unlinkability for the one-credential, unfiltered BBS/date holder -/
open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational
namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [DecidableEq G] [SampleableType F] [SampleableType (Nonzero F)]
  [SampleableType (Nonzero G)] [DecidableEq (Address F G G₂ u n)]
local notation "H" => Address F G G₂ u n
local notation "Out" => Output F G u n
local notation "Cred" => Credential F G u n

open Classical in
noncomputable def selectedOffer (P : Parameters F G G₂ u n) (pairs : List (Cred × Cred))
    (side : Bool) (q : Unit × ℕ) : ProbComp (Option Cred) := pure <| do
  let (l,r) ← pairs[q.2]?
  if admissible P q.1 l r then some (if side then r else l) else none

private theorem selected_observe_raw (P : Parameters F G G₂ u n) (A : UnlAdv H F Unit Cred Out)
    (pairs : List (Cred × Cred)) (side : Bool) (s : A.St) (σ : Cache H F) :
    observeHolder (selectedOffer P pairs side) ((honestRaw P).present ()) (A.guess s) σ =
      Prod.fst <$> (simulateQ (roImplWith (presImpl (honestRaw P) (admissible P) pairs side)) (A.guess s)).run σ := by
  classical
  have eval : (fun q => simulateQ roImpl (provided (selectedOffer P pairs side) ((honestRaw P).present ()) q)) =
      presImpl (honestRaw P) (admissible P) pairs side := by
    funext q
    cases hp : pairs[q.2]? with
    | none => simp [provided, selectedOffer, presImpl, hp]
    | some row =>
      rcases row with ⟨l,r⟩
      by_cases ha : admissible P q.1 l r <;> simp [provided, selectedOffer, presImpl, hp, ha]
  simp only [observeHolder, OracleObservation.output, withHolder_run, eval]

set_option exponentiation.threshold 512 in
noncomputable def wordUnlinkWorld (P : Parameters F G G₂ u n) {r : ℕ} [NeZero r]
    (codec : Fin r ≃ F) (A : UnlAdv H F Unit Cred Out) (side : Bool) : ProbComp Bool := do
  let ((pairs,s), σ) ← (simulateQ roImpl A.choose).run (fun _ => none)
  observeHolder (selectedOffer P pairs side)
    (fun c => wordHolder true P c codec (wordResidue <$> ($ᵗ Fin (2 ^ 384)))) (A.guess s) σ

set_option exponentiation.threshold 512 in
private theorem wordUnlinkWorld_tv (P : Parameters F G G₂ u n) {r : ℕ} [NeZero r]
    (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F) (A : UnlAdv H F Unit Cred Out)
    (qp : ℕ) (hq : ∀ s, IsQueryBoundP (A.guess s) (· matches .inr _) qp) (side : Bool) :
    letI : MeasurableSpace Bool := ⊤
    measureETVDist (wordUnlinkWorld P codec A side) (unlinkExp (honestRaw P) (admissible P) A side) ≤
      qp * (scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹ + (Nat.card F : ℝ≥0∞)⁻¹) := by
  let : MeasurableSpace Bool := ⊤
  unfold wordUnlinkWorld unlinkExp
  refine tv_bind_discrete_le _ _ _ _ fun ⟨⟨pairs,s⟩,σ⟩ => ?_
  have hh : IsQueryBoundP (A.guess s)
      (fun t : ((unifSpec + (H →ₒ F)) + ((Unit × ℕ) →ₒ Option Out)).Domain => t matches .inr _) qp := hq s
  have bound := wordHolder_observer_tv P hr codec (selectedOffer P pairs side) (A.guess s) qp (by
    convert hh using 1
    funext t
    cases t <;> rfl) σ
  rw [selected_observe_raw P A pairs side s σ] at bound
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using bound

set_option exponentiation.threshold 512 in
/-- Both sides use their original 48-octet draws, early identity/BBS refusals,
the same signed-date commitment and a shared adaptive proof oracle. -/
theorem wordHolder_unlinkability [SampleableType G] (P : Parameters F G G₂ u n)
    {r : ℕ} [NeZero r] (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F) (A : UnlAdv H F Unit Cred Out)
    (qp : ℕ) (hq : ∀ s, IsQueryBoundP (A.guess s) (· matches .inr _) qp) :
    ENNReal.absDiff (Pr{let b ← wordUnlinkWorld P codec A false}[b = true])
      (Pr{let b ← wordUnlinkWorld P codec A true}[b = true]) ≤
      2 * (qp * (scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹ + (Nat.card F : ℝ≥0∞)⁻¹)) := by
  let ref (side : Bool) := unlinkExp (honestRaw P) (admissible P) A side
  let real (side : Bool) := wordUnlinkWorld P codec A side
  let prob (p : ProbComp Bool) := Pr{let b ← p}[b = true]
  have zero : ENNReal.absDiff (prob (ref false)) (prob (ref true)) = 0 := unlinkAdv_raw_eq_zero P A
  rw [two_mul]
  refine (ENNReal.absDiff_triangle _ (prob (ref false)) _).trans (add_le_add
    ((absDiff_le_tv _ _).trans (wordUnlinkWorld_tv P hr codec A qp hq false)) ?_)
  refine (ENNReal.absDiff_triangle _ (prob (ref true)) _).trans ?_
  rw [zero, zero_add]
  change ENNReal.absDiff (prob (ref true)) (prob (real true)) ≤ _
  rw [show ENNReal.absDiff (prob (ref true)) (prob (real true)) =
      ENNReal.absDiff (prob (real true)) (prob (ref true)) from add_comm _ _]
  exact (absDiff_le_tv _ _).trans (wordUnlinkWorld_tv P hr codec A qp hq true)

end Socket.BbsDate.Profile
