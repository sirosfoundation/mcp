-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchConditioned
import DeviceBinding.AnonymousSearchWallet
import DeviceBinding.AuxiliaryEagerRestrict

/-! A counted, bounded SHAKE-word search in the fixed-public-SHA experiment.
The original is queried exactly once, and each trial returns its actual pass
output. Earlier reads are fixed in the supplied partial canonical table. -/

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Rewinding
open SharedShaReplay.ShakeFork SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

variable {Z A : Type} {honest : Nat}
abbrev SearchPort (Z : Type) := unifSpec + rerunSpec DigestWords Z

private def complete (prior : BindingDigest → Option Prefix128) (free : DigestWords) : DigestWords :=
  fun k => (prior k).getD (free k)

/-- The retained center plus the accepted trial's word and actual returned value. -/
def checkTrials (accepted : Z → Bool) (root : Z → BindingDigest) (c : DigestWords) (center : Z)
    {T : Nat} (xs : Fin T → Prefix128) (rows : Fin T → Z) : Z × Option (Prefix128 × Z) :=
  let k := root center
  let check := fun i => decide (xs i ≠ c k) && accepted (rows i) && decide (root (rows i) = k)
  (center, (firstPassing check id).map fun i => (xs i, rows i))

def trialRows (prior : BindingDigest → Option Prefix128) (accepted : Z → Bool)
    (root : Z → BindingDigest) (c : DigestWords) {T : Nat} (xs : Fin T → Prefix128) :
    OracleComp (SearchPort Z) (Z × Option (Prefix128 × Z)) := do
  let a ← (SearchPort Z).query (.inr (complete prior c))
  let rows ← EagerRestrict.readFin T (fun i => complete prior (Function.update c (root a) (xs i)))
  pure (checkTrials accepted root c a xs rows)

noncomputable def algorithm (prior : BindingDigest → Option Prefix128) (accepted : Z → Bool)
    (root : Z → BindingDigest) (T : Nat) : OracleComp (SearchPort Z) (Z × Option (Prefix128 × Z)) := do
  let c ← liftComp drawWords (SearchPort Z)
  let xs ← liftComp ($ᵗ (Fin T → Prefix128)) (SearchPort Z)
  trialRows prior (fun z => accepted z && (prior (root z)).isNone) root c xs

private theorem countingCoins (F : DigestWords → Z) {B : Type} (P : ProbComp B) (n : Nat) :
    (simulateQ (coins (S := Nat) + counted F) (liftComp P (SearchPort Z))).run n =
      (fun z => (z,n)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    simp only [liftComp_bind, liftComp_liftM_query, simulateQ_bind, StateT.run_bind, map_bind]
    change (StateT.lift (liftM (unifSpec.query q)) : StateT Nat ProbComp _).run n >>= _ = _
    rw [StateT.run_lift, bind_assoc]
    exact bind_congr fun v => ih v

private theorem rows_counted (F : DigestWords → Z) (prior : BindingDigest → Option Prefix128)
    (accepted : Z → Bool) (root : Z → BindingDigest) (c : DigestWords)
    {T : Nat} (xs : Fin T → Prefix128) (n : Nat) :
    (simulateQ (coins (S := Nat) + counted F) (trialRows prior accepted root c xs)).run n =
      let f := F ∘ complete prior
      pure (checkTrials accepted root c (f c) xs (fun i => f (Function.update c (root (f c)) (xs i))), n+1+T) := by
  simp only [trialRows, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, QueryImpl.add_apply_inr,
    counted, StateT.run_modify, bind_pure_comp, simulateQ_map, StateT.run_map, EagerRestrict.readFin_counted,
    map_pure, bind_map_left]
  rfl

private theorem check_none (F : DigestWords → Z) (accepted : Z → Bool) (root : Z → BindingDigest)
    (c : DigestWords) {T : Nat} (xs : Fin T → Prefix128) :
    (checkTrials accepted root c (F c) xs (fun i => F (Function.update c (root (F c)) (xs i)))).2 = none ↔
      firstPassing (partnerTest F accepted root (fun _ w => w) c) xs = none := by
  simp only [checkTrials, Option.map_eq_none_iff, firstPassing_none, partnerTest, id_eq]
  constructor <;> intro miss i <;> specialize miss i <;>
    simp_all [Bool.and_eq_false_imp]

theorem algorithm_counted (F : DigestWords → Z) (prior : BindingDigest → Option Prefix128)
    (accepted : Z → Bool) (root : Z → BindingDigest) (T : Nat) :
    (simulateQ (coins (S := Nat) + counted F) (algorithm prior accepted root T)).run 0 =
      (do let c ← drawWords
          let xs ← $ᵗ (Fin T → Prefix128)
          let f := F ∘ complete prior
          let good := fun z => accepted z && (prior (root z)).isNone
          pure (checkTrials good root c (f c) xs (fun i => f (Function.update c (root (f c)) (xs i))), 1+T)) := by
  simp only [algorithm, simulateQ_bind, StateT.run_bind, countingCoins, bind_map_left, rows_counted]

/-- Select the whole indexed scheduler's output and count, after the physical
wallet and its forwarded signing calls have actually run. -/
noncomputable def run (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) A)
    (prior : BindingDigest → Option Prefix128)
    (accepted : A × Signing.Log P256Scalar (SignRequest honest) → Bool)
    (root : A × Signing.Log P256Scalar (SignRequest honest) → BindingDigest) (T : Nat) (logs : Logs honest) :=
  let passes := fun c => openPass (answersAt sha (joinedShake outside c)) P
  let addressed := Signing.fixedTapeSchedule passes (algorithm prior accepted root T)
  let forwarded := (simulateQ Signing.Table.forward addressed).run (fun _ => none)
  (fun z => z.1.1) <$> fixedPublic sha outside (runWallet keys (Signing.ReplayAuxiliary.embed forwarded) logs)

/-- The probability is taken over both private tables, the uniform original
SHAKE completion and the independent trials. Every success returns the
actual second wallet output, and every run uses one original plus T retries.
The analysis fixes physical SHA, exterior SHAKE and the earlier canonical
observations. The miss event scores original acceptances at free roots. -/
theorem run_miss (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) A)
    (prior : BindingDigest → Option Prefix128)
    (accepted : A × Signing.Log P256Scalar (SignRequest honest) → Bool)
    (root : A × Signing.Log P256Scalar (SignRequest honest) → BindingDigest) (q h T : Nat)
    (budget : IsQueryBoundP P asksShake q) (logs : Logs honest) :
    let good := fun z => accepted z && (prior (root z)).isNone
    Pr{let z ← run keys sha outside P prior accepted root T logs}[good z.1.1 = true ∧ z.1.2 = none] ≤
      (((q+1) * (1+h) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) +
        searchTail (Fintype.card Prefix128) h T := by
  intro good
  let views := fun c => answersAt sha (joinedShake outside c)
  let alg := algorithm prior accepted root T
  obtain ⟨addresses, law⟩ := runWallet_schedule_eager keys sha outside views P alg logs
  unfold run
  rw [law.prEvent_eq _]
  apply prEvent_bind_le_of_forall_le
  intro table
  apply prEvent_bind_le_of_forall_le_of_support
  intro F supported
  have bound := supported_search_miss (fun k => (table k).getD none) sha outside P F q h T budget supported
    prior accepted root
  let bad := fun z : ((A × Signing.Log P256Scalar (SignRequest honest)) ×
      Option (Prefix128 × (A × Signing.Log P256Scalar (SignRequest honest)))) × Nat =>
    good z.1.1 = true ∧ z.1.2 = none
  let miss := fun z : (A × Signing.Log P256Scalar (SignRequest honest)) × Option Prefix128 =>
    good z.1 = true ∧ z.2 = none
  have eq : bad <$> (simulateQ (coins (S := Nat) + counted F) alg).run 0 =
      miss <$> familySearch F prior accepted root T := by
    simp only [alg, algorithm_counted, familySearch, map_bind, map_pure, Functor.map_map]
    apply bind_congr
    intro c
    rw [map_eq_bind_pure_comp]
    apply bind_congr
    intro xs
    apply congrArg pure
    apply propext
    exact and_congr_right' (check_none (F ∘ complete prior) good root c xs)
  change prEvent (bad <$> _) ≤ _
  rw [eq]
  exact bound

theorem run_count (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) A)
    (prior : BindingDigest → Option Prefix128)
    (accepted : A × Signing.Log P256Scalar (SignRequest honest) → Bool)
    (root : A × Signing.Log P256Scalar (SignRequest honest) → BindingDigest) (T : Nat) (logs : Logs honest) :
    ∀ z ∈ support (run keys sha outside P prior accepted root T logs), z.2 = 1+T := by
  let views := fun c => answersAt sha (joinedShake outside c)
  obtain ⟨_, law⟩ := runWallet_schedule_eager keys sha outside views P (algorithm prior accepted root T) logs
  unfold run
  rw [support_eq_of_evalDistEq law]
  intro z hz
  obtain ⟨_, _, h₁⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨F, _, h₂⟩ := (mem_support_bind_iff _ _ _).mp h₁
  rw [algorithm_counted] at h₂
  obtain ⟨_, _, h₃⟩ := (mem_support_bind_iff _ _ _).mp h₂
  obtain ⟨_, _, done'⟩ := (mem_support_bind_iff _ _ _).mp h₃
  rw [mem_support_pure_iff] at done'
  exact congrArg Prod.snd done'

end DeviceBinding.AnonymousEnrollment.Search
