-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2ScalarSlots
import Socket.Proofs.Priv.Stat

/-! # One-lookup continuations of the mixed presentation -/

namespace DeviceBinding.AcceptedTranscript.G2

open CanonicalFourSlot Socket OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024

/-- The projections at the three registered DSTs are disjoint, including when
    the two payload byte arrays happen to be equal. -/
theorem scalarKey_eq_slot {i j : Fin 3} {a b : ByteArray}
    (h : scalarKey i a = scalarKey j b) : i = j := by
  have atInterface := congrArg (mixedAddressRole (DeviceKey := LogicalDeviceKey)) h
  rw [scalarKey_role, scalarKey_role] at atInterface
  exact Fin.castSucc_injective _ (mixedAddress_identifies_slot _ _ _ _ atInterface)

theorem scalarKey_ne_of_slot_ne {i j : Fin 3} (hne : i ≠ j) (a b : ByteArray) :
    scalarKey i a ≠ scalarKey j b := fun h => hne (scalarKey_eq_slot h)

theorem scalarKey_ne_device (i : Fin 3) (a : ByteArray) (k : LogicalDeviceKey) :
    scalarKey i a ≠ Sum.inr k := by
  fin_cases i <;> exact Sum.inl_ne_inr

/-- Cover only the cache projection at this slot's actual DST. -/
def CoversScalarSlot {Device : Type} (slot : Fin 3) (prior : Finset ByteArray)
    (cache : Cache Key (FieldWord × Device)) : Prop :=
  ∀ text, (cache (scalarKey slot text)).isSome = true → text ∈ prior

theorem coversScalarSlot_update_other {Device : Type} {slot other : Fin 3}
    {prior : Finset ByteArray} {cache : Cache Key (FieldWord × Device)}
    (h : CoversScalarSlot slot prior cache) (distinct : slot ≠ other)
    (text : ByteArray) (a : Option (FieldWord × Device)) :
    CoversScalarSlot slot prior (Function.update cache (scalarKey other text) a) := by
  intro q hq
  rw [Function.update_of_ne (scalarKey_ne_of_slot_ne distinct q text)] at hq
  exact h q hq

theorem coversScalarSlot_update_device {Device : Type} {slot : Fin 3} {prior : Finset ByteArray}
    {cache : Cache Key (FieldWord × Device)} (h : CoversScalarSlot slot prior cache)
    (key : LogicalDeviceKey) (a : Option (FieldWord × Device)) :
    CoversScalarSlot slot prior (Function.update cache (Sum.inr key) a) := by
  intro q hq
  rw [Function.update_of_ne (scalarKey_ne_device slot q key)] at hq
  exact h q hq

namespace ScalarContinuation

variable {Device A Tape : Type} [SampleableType Device]

/-- The real lookup retains its cached padded answer, and a pre-query abort
    leaves the original mixed table in place. -/
noncomputable def lookup (key : Key) (keep : Bool) (out : FieldWord → A)
    (cache : Cache Key (FieldWord × Device)) : ProbComp (Option A × Cache Key (FieldWord × Device)) :=
  if keep then do
    let (answer, next) ← (roStep key).run cache
    pure (some (out answer.1), next)
  else pure (none, cache)

/-- Program precisely the queried key with a fresh padded answer, or keep the
    cache and return an abort when that key already has an answer. -/
noncomputable def program (key : Key) (keep : Bool) (out : A) (answer : FieldWord × Device)
    (cache : Cache Key (FieldWord × Device)) : Option A × Cache Key (FieldWord × Device) :=
  if keep && (cache key).isNone then
    (some out, Function.update cache key (some answer))
  else (none, cache)

theorem lookup_program_eq_of_fresh (key : Key) (keep : Bool) (out : FieldWord → A)
    (cache : Cache Key (FieldWord × Device)) (fresh : cache key = none) :
    lookup key keep out cache =ᵈ
      (do let a ← $ᵗ (FieldWord × Device); pure (program key keep (out a.1) a cache)) := by
  cases keep
  · simp only [lookup, Bool.false_eq_true, ↓reduceIte, program, Bool.false_and]
    exact (EvalDistEq.bind_const _ _).symm
  · simp only [lookup, ↓reduceIte, program, fresh, Option.isNone_none, Bool.true_and]
    rw [roStep_run_fresh _ _ fresh, bind_map_left]

/-- Replacing one reached mixed-oracle lookup by programming costs only a
    hit in its own DST projection. Both branches retain the complete cache. -/
theorem lookup_program_tv (draw : ProbComp Tape) (slot : Fin 3) (text : Tape → ByteArray)
    (keep : Tape → Bool) (out : Tape → FieldWord → A) (cache : Cache Key (FieldWord × Device))
    (prior : Finset ByteArray) (cover : CoversScalarSlot slot prior cache) {β : ℝ≥0∞}
    (point : ∀ q, Pr{let t ← draw}[text t = q] ≤ β) :
    letI : MeasurableSpace (Option A × Cache Key (FieldWord × Device)) := ⊤
    measureETVDist
      (draw >>= fun t => lookup (scalarKey slot (text t)) (keep t) (out t) cache)
      (draw >>= fun t => do
        let a ← $ᵗ (FieldWord × Device)
        pure (program (scalarKey slot (text t)) (keep t) (out t a.1) a cache)) ≤
      (prior.card : ℝ≥0∞) * β := by
  let : MeasurableSpace (Option A × Cache Key (FieldWord × Device)) := ⊤
  let : MeasurableSpace Tape := ⊤
  let bad : Set Tape := {t | text t ∈ prior}
  have split := measureETVDist_bind_bind_le_of_bad draw
    (fun t => lookup (scalarKey slot (text t)) (keep t) (out t) cache)
    (fun t => do
      let a ← $ᵗ (FieldWord × Device)
      pure (program (scalarKey slot (text t)) (keep t) (out t a.1) a cache))
    Measurable.of_discrete Measurable.of_discrete (bad := bad) MeasurableSet.of_discrete 0 ?_
  · have mass : 𝒟[draw] bad = Pr{let t ← draw}[text t ∈ prior] :=
      (prEvent_eq_evalDist_of_discrete draw (fun t => text t ∈ prior)).symm
    rw [mass, zero_mul, add_zero] at split
    refine split.trans ?_
    calc
      _ ≤ Pr{let t ← draw}[∃ q ∈ prior, text t = q] :=
        prEvent_mono _ _ _ (fun t h => ⟨text t, h, rfl⟩)
      _ ≤ ∑ q ∈ prior, Pr{let t ← draw}[text t = q] := prEvent_exists_finset_le _ _ _
      _ ≤ ∑ _q ∈ prior, β := Finset.sum_le_sum (fun q _ => point q)
      _ = (prior.card : ℝ≥0∞) * β := by rw [Finset.sum_const, nsmul_eq_mul]
  · filter_upwards with t ht
    have fresh : cache (scalarKey slot (text t)) = none := by
      cases eq : cache (scalarKey slot (text t)) with
      | none => rfl
      | some a => exact (ht (cover _ (by simp [eq]))).elim
    rw [Socket.measureETVDist_congr (lookup_program_eq_of_fresh _ _ _ _ fresh) EvalDistEq.rfl,
      measureETVDist_self]

omit [SampleableType Device] in
theorem program_other {key j : Key} (distinct : j ≠ key) (keep : Bool) (out : A)
    (answer : FieldWord × Device) (cache : Cache Key (FieldWord × Device)) :
    (program key keep out answer cache).2 j = cache j := by
  unfold program
  split
  · exact Function.update_of_ne distinct _ _
  · rfl

omit [SampleableType Device] in
theorem program_preserves {key j : Key} (keep : Bool) (out : A)
    (answer : FieldWord × Device) (cache : Cache Key (FieldWord × Device)) {a : FieldWord × Device}
    (present : cache j = some a) : (program key keep out answer cache).2 j = some a := by
  by_cases eq : j = key
  · subst j
    simp [program, present]
  · exact (program_other eq keep out answer cache).trans present

end ScalarContinuation

end DeviceBinding.AcceptedTranscript.G2
