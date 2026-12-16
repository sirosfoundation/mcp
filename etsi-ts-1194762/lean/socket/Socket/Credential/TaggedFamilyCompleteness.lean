-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedFamilyMarginal
import Socket.Credential.TaggedFamilyVerifier
import Socket.Credential.TaggedAppend
import Socket.Credential.IndependentCompleteness

/-! # Charging the actual local failure probabilities on the prior cache

A missed announcement is charged to that role. Once all announcements
are present, each response has its true single-query marginal even if
addresses repeat. The final gate must release when every role succeeds.
-/

namespace Socket.Credential.TaggedFamily
open OracleComp OracleSpec ENNReal Star Tagged MeasureTheory

variable {n : ℕ} {H R O : Type} {T A Stmt Proof First : Fin n → Type}
    [DecidableEq H] [SampleableType R]
    (extract : ∀ i, A i → Option (Stmt i × Proof i))
    (pack : (∀ i, A i) → Option O) (roles : ∀ i, Role (T i) (A i) H R)
    (σ : Cache H R)

def Releases : Prop :=
  ∀ v, (∀ i, (extract i (v i)).isSome) → (pack v).isSome

noncomputable def fee (i : Fin n) : ℝ≥0∞ :=
  Pr{let z ← runOne σ (roles i)}[z.1.bind (extract i) = none]

theorem attempt_le (combine : Releases extract pack) (t : ∀ i, T i) :
    Pr{let z ← attempt σ pack roles t}[z.1 = none] ≤
      ∑ i, Pr{let z ← single σ (roles i) (t i)}[z.1.bind (extract i) = none] := by
  classical
  by_cases all : ∀ i, ((roles i).ask (t i)).isSome
  · let a (i : Fin n) := ((roles i).ask (t i)).get (all i)
    have ask (i : Fin n) : (roles i).ask (t i) = some (a i) := (Option.some_get _).symm
    have ok : keys roles t = some a := (gather_all _ _).mpr ask
    have law : attempt σ pack roles t =
        (fun z => (pack (answer roles t z.1),z.2)) <$> reads σ a := by
      rw [attempt,ok,map_eq_bind_pure_comp]
      rfl
    rw [law,prEvent_map]
    let bad (i : Fin n) (z : (Fin n → R) × Cache H R) :=
      extract i ((roles i).answer (t i) (z.1 i)) = none
    refine le_trans ?_ ((prEvent_exists_le (reads σ a) bad).trans (Finset.sum_le_sum ?_))
    · refine prEvent_mono _ _ _ ?_
      intro z gone
      by_contra! h
      exact Option.isSome_iff_ne_none.mp (combine _ (fun i =>
        Option.isSome_iff_ne_none.mpr (h i))) gone
    · intro i _
      have equal := (marginal σ a i).prEvent_eq
        (fun r => extract i ((roles i).answer (t i) r) = none)
      rw [prEvent_map,prEvent_map] at equal
      rw [single,ask i]
      change _ ≤ Pr{let z ← ((roStep (a i)).run σ >>= fun x =>
        pure (some ((roles i).answer (t i) x.1),x.2))}[z.1.bind (extract i) = none]
      rw [bind_pure_comp,prEvent_map]
      exact equal.le
  · push Not at all
    obtain ⟨i,missing⟩ := all
    refine (prEvent_le_one _).trans (le_trans ?_ (Finset.single_le_sum
      (f := fun j => Pr{let z ← single σ (roles j) (t j)}[z.1.bind (extract j) = none])
      (fun _ _ => zero_le) (Finset.mem_univ i)))
    have eq : (roles i).ask (t i) = none :=
      of_not_not fun h => missing (Option.isSome_iff_ne_none.mpr h)
    simp [single,eq]

theorem abort_le (combine : Releases extract pack) :
    Pr{let z ← play σ pack roles}[z.1 = none] ≤ ∑ i, fee extract roles σ i := by
  let : MeasurableSpace (∀ i, T i) := ⊤
  let draw := Independent.packages (fun i => (roles i).tape)
  rw [play,prEvent_bind_eq_lintegral_of_discrete]
  refine (lintegral_mono (attempt_le extract pack roles σ combine)).trans ?_
  rw [lintegral_finsetSum _ (fun i _ => Measurable.of_discrete)]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (Independent.packages_marginal (fun j => (roles j).tape) i).bind_left
    (single σ (roles i))
  rw [bind_map_left] at h
  have E := h.prEvent_eq (fun z => z.1.bind (extract i) = none)
  rw [prEvent_bind_eq_lintegral_of_discrete] at E
  exact E.le

variable [DecidableEq R] (S : StarSetting n Stmt Proof First H R O)

theorem completeness (check : LocalChecks S extract roles) (wiring : Faithful S extract pack)
    (combine : Releases extract pack) (δ : Fin n → ℝ≥0∞)
    (each : ∀ i, fee extract roles σ i ≤ δ i) :
    Pr{let z ← recorded S (play σ pack roles)}[z.2.1 ≠ some true] ≤ ∑ i, δ i := by
  rw [failure_eq S extract pack roles σ check wiring]
  exact (abort_le extract pack roles σ combine).trans (Finset.sum_le_sum (fun i _ => each i))

end Socket.Credential.TaggedFamily
