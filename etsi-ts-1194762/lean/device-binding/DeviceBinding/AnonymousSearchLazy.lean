-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPrefix

/-! Transport the adaptive prelude and retained-original search to jointly lazy
SHA-256 and SHAKE. The SHA footprint covers the canonical word sampling inside
the program, so it can be drawn before that sampling. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.ShakeFork
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
variable {A B St : Type} {honest : Nat}

private theorem shaDraw_le (coins : ProbComp B) (raw : B → OracleComp Raw A)
    (initial : Cache) (event : A → Prop) (b : ENNReal)
    (each : ∀ sha, Pr{let z ← (coins >>= fun d => simulateQ (Signing.Table.fixed sha) (raw d))}[event z] ≤ b) :
    Pr{let z ← (coins >>= fun d => Prod.fst <$> runPublic (raw d) initial)}[event z] ≤ b := by
  rw [← runPublic_independent_prelude coins raw initial]
  let physical := liftComp coins Raw >>= raw
  obtain ⟨keys,covers⟩ := Signing.Table.finiteKeys physical
  have law := Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) physical keys 0 initial covers
  change Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) physical initial}[event z] ≤ b
  rw [← law.prEvent_eq event]
  apply prEvent_bind_le_of_forall_le
  intro cache
  let sha := fun k => (cache k).getD 0
  change Pr{let z ← simulateQ (Signing.Table.fixed sha) physical}[event z] ≤ b
  simpa only [physical, simulateQ_bind, Signing.simulateQ_fixed_liftCoins] using each sha

theorem mixedPublic_averaged_le (P : OracleComp MixedPublicReads A) (initial : Cache)
    (event : A → Prop) (b : ENNReal)
    (each : ∀ sha outside, Pr{let z ← (drawWords >>= fun d => fixedPublic sha (joinedShake outside d) P)}[event z] ≤ b) :
    Pr{let z ← runMixedPublic P initial}[event z] ≤ b := by
  obtain ⟨ft,law⟩ := mixedPublic_lazyShakeLaw P initial
  rw [← (law ft (fun _ h => h)).prEvent_eq event]
  apply prEvent_bind_le_of_forall_le
  intro ext
  let outside := exteriorShakeTable ft ext
  let raw := fun (d : DigestWords) => fixedMixedShake (joinedShake outside d) P
  apply shaDraw_le ($ᵗ DigestWords) raw initial event b
  intro sha
  change Pr{let z ← (($ᵗ DigestWords) >>= fun d => fixedPublic sha (joinedShake outside d) P)}[event z] ≤ b
  have sampler : ($ᵗ DigestWords) =ᵈ drawWords :=
    EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel _ _)
  rw [(sampler.bind_left (fun d => fixedPublic sha (joinedShake outside d) P)).prEvent_eq event]
  exact each sha outside

private theorem fixed_coins (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (coins : ProbComp A) :
    fixedPublic sha shake (liftComp coins MixedPublicReads) = coins := by
  induction coins using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n cont ih =>
    rw [liftComp_bind, fixedPublic_bind]
    apply bind_congr ih

/-- Registration can abort. Further private coins, including the nonce, are
sampled after the prelude and before the original, in the public experiment. -/
noncomputable def recordedSearch (prelude : OracleComp MixedPublicReads A)
    (after : A → ProbComp (Option St)) (keys : St → Fin honest → EnrollmentSecret)
    (wallet : St → OracleComp (WalletClient honest) B) (accepted : St → B → Bool)
    (root : St → B → BindingDigest) (T : Nat) (logs : St → Logs honest) : OracleComp MixedPublicReads Bool := do
  let (a,reads) ← recordPrefix prelude
  match ← liftComp (after a) MixedPublicReads with
  | none => pure false
  | some s =>
    let prior := PrefixHashRead.shakeRootAt reads
    let xs ← liftComp ($ᵗ (Fin T → Prefix128)) MixedPublicReads
    let z ← runWallet (keys s) (originalAndTrials (wallet s) (accepted s) (root s) prior xs) (logs s)
    pure (missed (fun out => accepted s out && (prior (root s out)).isNone) z.1)

/-- Included in this mass are failures of accepted originals with an untouched
observed root. It averages over the actual adaptive public prelude, issuer and
nonce coins, enrolled keys, independent public ports, indexed signing,
private replay tape and all T physical candidate passes. -/
theorem recordedSearch_miss (prelude : OracleComp MixedPublicReads A)
    (after : A → ProbComp (Option St)) (keys : St → Fin honest → EnrollmentSecret)
    (wallet : St → OracleComp (WalletClient honest) B) (accepted : St → B → Bool)
    (root : St → B → BindingDigest) (q h T : Nat) (logs : St → Logs honest)
    (budget : ∀ s, IsQueryBoundP (wallet s) asksShake q) (initial : Cache) :
    Pr{let z ← runMixedPublic (recordedSearch prelude after keys wallet accepted root T logs) initial}[z = true] ≤
      (((q+1) * (1+h) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) + searchTail (Fintype.card Prefix128) h T := by
  apply mixedPublic_averaged_le
  intro sha outside
  let alg := fun s reads xs => runWallet (keys s)
    (originalAndTrials (wallet s) (accepted s) (root s) (PrefixHashRead.shakeRootAt reads) (T := T) xs) (logs s)
  let score := fun s reads (z : (B × Option (Prefix128 × B)) × Logs honest) =>
    missed (fun out => accepted s out && ((PrefixHashRead.shakeRootAt reads) (root s out)).isNone) z.1
  let next := fun (z : A × List PrefixHashRead) (d : DigestWords) =>
    after z.1 >>= fun
      | none => pure false
      | some s => do
        let xs ← $ᵗ (Fin T → Prefix128)
        score s z.2 <$> fixedPublic sha (joinedShake outside d) (alg s z.2 xs)
  have exactLaw := recordedPrefix_completion sha outside prelude [] next
  have actual : (drawWords >>= fun d => fixedPublic sha (joinedShake outside d)
      (recordedSearch prelude after keys wallet accepted root T logs)) =
    (do let d ← drawWords
        let z ← fixedPublic sha (joinedShake outside d) (recordPrefixFrom prelude [])
        next z d) := by
    apply bind_congr
    intro d
    unfold recordedSearch
    rw [fixedPublic_bind]
    apply bind_congr
    rintro ⟨a,reads⟩
    rw [fixedPublic_bind, fixed_coins]
    apply bind_congr
    rintro (_|s)
    · rfl
    · simp only [fixedPublic_bind, fixed_coins, alg, score]
      apply bind_congr
      intro xs
      rw [map_eq_bind_pure_comp]
      rfl
  rw [actual]
  have empty (d : DigestWords) : filled (PrefixHashRead.shakeRootAt []) d = d := rfl
  simp only [empty] at exactLaw
  rw [← exactLaw.prEvent_eq (· = true)]
  apply prEvent_bind_le_of_forall_le
  rintro ⟨a,reads⟩
  let prior := PrefixHashRead.shakeRootAt reads
  have swap := OracleComp.EvalDistEq.bind_bind_swap drawWords (after a) (fun d state =>
    match state with
    | none => pure false
    | some s => do
      let xs ← $ᵗ (Fin T → Prefix128)
      score s reads <$> fixedPublic sha (joinedShake outside (filled prior d)) (alg s reads xs))
  rw [show (drawWords >>= fun d => next (a,reads) (filled prior d)) = _ from rfl, swap.prEvent_eq (· = true)]
  apply prEvent_bind_le_of_forall_le
  rintro (_|s)
  · simp [prEvent_norm]
  · have bound := actualCompletion_miss (keys s) sha outside (wallet s) prior (accepted s) (root s)
      q h T (budget s) (logs s)
    have proj : (drawWords >>= fun d => do
          let xs ← $ᵗ (Fin T → Prefix128)
          score s reads <$> fixedPublic sha (joinedShake outside (filled prior d)) (alg s reads xs)) =
        score s reads <$> actualCompletion (keys s) sha outside (wallet s) prior (accepted s) (root s) T (logs s) := by
      simp only [actualCompletion, map_bind]
      rfl
    rw [proj, prEvent_map]
    simpa only [score, missed, Bool.and_eq_true, Option.isNone_iff_eq_none, prior] using bound

end DeviceBinding.AnonymousEnrollment.Search
