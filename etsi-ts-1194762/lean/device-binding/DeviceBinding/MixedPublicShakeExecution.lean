-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedProvisionedRead
import DeviceBinding.ExteriorShakeTable

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer
open CanonicalFourSlot Socket
open Signing.ReplayAuxiliary (resolve)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private abbrev ShakeCache := Signing.Table.Cache ByteArray Prefix128

private noncomputable def stageMixedSHA : QueryImpl MixedPublicReads (StateT Cache (OracleComp ShakeProjection.RawShake))
  | .inl t => fun c => liftComp ((Signing.Table.impl (fun _ => $ᵗ BindingDigest) t).run c) ShakeProjection.RawShake
  | .inr key => StateT.lift (ShakeProjection.RawShake.query (.inr key))

private noncomputable def remainingShake {A : Type} (P : OracleComp MixedPublicReads A) (cache : Cache) :
    OracleComp ShakeProjection.RawShake A :=
  Prod.fst <$> (simulateQ stageMixedSHA P).run cache

/-- The two public ports use separate lazy caches. SHA requests, SHAKE
requests and wallet coins still follow the adaptive order of the client. -/
noncomputable def runMixedPublic {A : Type} (P : OracleComp MixedPublicReads A) (cache : Cache) : ProbComp A :=
  Signing.Table.run (fun _ => $ᵗ Prefix128) (remainingShake P cache) (fun _ => none)

private theorem lazyShake_liftCoins {B : Type} (draw : ProbComp B) (cache : ShakeCache) :
    (simulateQ (Signing.Table.impl (K := ByteArray) (fun _ => $ᵗ Prefix128))
      (liftComp draw ShakeProjection.RawShake)).run cache = (·, cache) <$> draw := by
  rw [liftComp_eq_liftM]
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t s
  rw [liftComp_query]
  change (simulateQ (Signing.Table.impl (K := ByteArray) (fun _ => $ᵗ Prefix128))
    (ShakeProjection.RawShake.query (.inl t) : OracleComp ShakeProjection.RawShake (unifSpec.Range t))).run s = _
  rw [simulateQ_spec_query]
  rfl

/-- A schema registration read uses the very same lazy SHA-256 cell as all
later SHA requests. A hit makes no additional draw, and the SHAKE cache and
all state carried by the continuation are untouched by this SHA-only step. -/
theorem runMixedPublic_registerSchema {A : Type} (address : ByteArray)
    (next : BindingDigest → OracleComp MixedPublicReads A) (cache : Cache) :
    runMixedPublic (MixedPublicReads.query (.inl (.inr address)) >>= next) cache =
      match cache address with
      | some digest => runMixedPublic (next digest) cache
      | none => ($ᵗ BindingDigest) >>= fun digest =>
          runMixedPublic (next digest) (Function.update cache address (some digest)) := by
  simp only [runMixedPublic, remainingShake, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind, stageMixedSHA, map_bind]
  change Signing.Table.run (fun _ => $ᵗ Prefix128)
    (liftComp ((Signing.Table.impl (K := ByteArray) (fun _ => $ᵗ BindingDigest) (.inr address)).run cache)
      ShakeProjection.RawShake >>= fun z => Prod.fst <$> (simulateQ stageMixedSHA (next z.1)).run z.2)
    (fun _ => none) = _
  have step : (Signing.Table.impl (K := ByteArray) (fun _ => $ᵗ BindingDigest) (.inr address)).run cache =
      match cache address with
      | some digest => pure (digest, cache)
      | none => (fun digest => (digest, Function.update cache address (some digest))) <$> ($ᵗ BindingDigest) := by
    cases lookup : cache address <;>
      simp only [Signing.Table.impl, StateT.run, lookup]; rfl
  rw [step]
  cases cell : cache address with
  | some digest => simp only [liftComp_pure, pure_bind]
  | none =>
    simp only [Signing.Table.run, simulateQ_bind, StateT.run_bind, lazyShake_liftCoins,
      bind_map_left, map_bind]
    rfl

/-- Starting with the empty cache, obtain the registered digest from the
first real SHA request and let setup and the original game depend on it. -/
theorem runMixedPublic_registerSchema_first {A : Type} (address : ByteArray)
    (next : BindingDigest → OracleComp MixedPublicReads A) :
    runMixedPublic (MixedPublicReads.query (.inl (.inr address)) >>= next) (fun _ => none) =
      ($ᵗ BindingDigest) >>= fun digest =>
        runMixedPublic (next digest) (Function.update (fun _ => none) address (some digest)) :=
  runMixedPublic_registerSchema address next (fun _ => none)

private theorem mixed_fixed_state {A : Type} (P : OracleComp MixedPublicReads A)
    (shake : ByteArray → Prefix128) (cache : Cache) :
    simulateQ (Signing.Table.fixed shake) ((simulateQ stageMixedSHA P).run cache) =
      runPublic (fixedMixedShake shake P) cache := by
  induction P using OracleComp.inductionOn generalizing cache with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [fixedMixedShake, runPublic, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    cases t with
    | inl t =>
      simp only [stageMixedSHA, resolve, simulateQ_spec_query]
      change (simulateQ (Signing.Table.fixed shake)
        (liftComp ((Signing.Table.impl (fun _ => $ᵗ BindingDigest) t).run cache) ShakeProjection.RawShake) >>= _) = _
      rw [Signing.simulateQ_fixed_liftCoins]
      exact bind_congr fun z => ih z.1 z.2
    | inr k =>
      simp only [stageMixedSHA, StateT.run_lift, simulateQ_bind, simulateQ_spec_query,
        Signing.Table.fixed, simulateQ_pure, pure_bind, resolve, StateT.run_pure]
      exact ih (shake k) cache

private theorem remainingShake_fixed {A : Type} (P : OracleComp MixedPublicReads A)
    (shake : ByteArray → Prefix128) (cache : Cache) :
    simulateQ (Signing.Table.fixed shake) (remainingShake P cache) =
      Prod.fst <$> runPublic (fixedMixedShake shake P) cache := by
  rw [remainingShake, simulateQ_map, mixed_fixed_state]

private def collectShake : List ByteArray → ShakeCache → OracleComp ShakePort ShakeCache
  | [], cache => pure cache
  | key :: keys, cache =>
    match cache key with
    | some _ => collectShake keys cache
    | none => ShakePort.query key >>= fun w => collectShake keys (Function.update cache key (some w))

private theorem collectShake_lazy (keys : List ByteArray) (cache : ShakeCache) :
    (simulateQ randomOracle (collectShake keys cache)).run' ⟨cache⟩ =
      Signing.Table.prefill (fun _ => $ᵗ Prefix128) keys cache := by
  induction keys generalizing cache with
  | nil => simp [collectShake, Signing.Table.prefill]
  | cons k ks ih =>
    cases held : cache k with
    | some _ => simpa only [collectShake, Signing.Table.prefill, held] using ih cache
    | none =>
      have step : (randomOracle (spec := ShakePort) k).run ⟨cache⟩ =
          (fun w : Prefix128 => (w, ⟨Function.update cache k (some w)⟩)) <$> ($ᵗ Prefix128) := by
        rw [randomOracle.run_eq]
        simp [held]
        rfl
      simp only [collectShake, Signing.Table.prefill, held, StateT.run'_eq, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, step, bind_map_left, map_bind]
      exact bind_congr fun w => ih _

private theorem collectShake_fixed (keys : List ByteArray) (cache : ShakeCache) (f : ByteArray → Prefix128)
    (agrees : ∀ k v, cache k = some v → v = f k) :
    ∀ x, x ∈ keys ∨ cache x = some (f x) → run (collectShake keys cache) f x = some (f x) := by
  induction keys generalizing cache with
  | nil =>
    intro x h
    exact h.resolve_left (by simp)
  | cons k ks ih =>
    intro x hx
    cases h : cache k with
    | some v =>
      simp only [collectShake, h]
      apply ih cache agrees x
      rcases hx with first | cached
      · rcases List.mem_cons.mp first with rfl | inTail
        · exact Or.inr ((agrees _ _ h) ▸ h)
        · exact Or.inl inTail
      · exact Or.inr cached
    | none =>
      simp only [collectShake, h, run, simulateQ_bind, simulateQ_spec_query]
      have after : ∀ j v, Function.update cache k (some (f k)) j = some v → v = f j := by
        intro j v found
        by_cases eq : j = k
        · subst j
          simpa using found.symm
        · exact agrees j v (by simpa [Function.update_of_ne eq] using found)
      apply ih _ after x
      rcases hx with first | cached
      · rcases List.mem_cons.mp first with rfl | inTail
        · exact Or.inr (by simp)
        · exact Or.inl inTail
      · by_cases eq : x = k
        · subst x; exact Or.inr (by simp)
        · exact Or.inr (by simpa [Function.update_of_ne eq] using cached)

private theorem fixedShake_agree {A : Type} (P : OracleComp ShakeProjection.RawShake A) (keys : List ByteArray)
    (reachable : IsQueryBoundP P (fun t => Signing.Table.outside keys t = true) 0)
    (f g : ByteArray → Prefix128) (same : ∀ k ∈ keys, f k = g k) :
    simulateQ (Signing.Table.fixed f) P = simulateQ (Signing.Table.fixed g) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at reachable
    have skip := reachable.1.resolve_right (by omega)
    have rest := reachable.2
    cases t with
    | inl n =>
      simp only [simulateQ_bind, simulateQ_spec_query, Signing.Table.fixed]
      exact bind_congr fun w => ih _ (by simpa [Signing.Table.outside] using rest w)
    | inr k =>
      have hk : k ∈ keys := by simpa [Signing.Table.outside] using skip
      simp only [simulateQ_bind, simulateQ_spec_query, Signing.Table.fixed, pure_bind, same _ hk]
      exact ih _ (by simpa [Signing.Table.outside,hk] using rest (g k))

/-- Finite independent SHAKE presampling gives the same output law as a lazy
SHAKE port while SHA continues lazily in both experiments. The footprint
covers every SHAKE path of the mixed adaptive client. -/
theorem mixedPublic_lazyShakeLaw {A : Type} (P : OracleComp MixedPublicReads A) (cache : Cache) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ (↥keys → Prefix128)) >>= fun ext => ($ᵗ DigestWords) >>= fun words =>
        Prod.fst <$> runPublic (fixedMixedShake (joinedShake (exteriorShakeTable keys ext) words) P) cache)
        =ᵈ runMixedPublic P cache := by
  classical
  let source := remainingShake P cache
  obtain ⟨addresses,reach⟩ := Signing.Table.finiteKeys source
  let empty : ShakeCache := fun _ => none
  let collect := collectShake addresses empty
  refine ⟨possibleQueryKeys collect, fun keys covers => ?_⟩
  let table := fun (ext : ↥keys → Prefix128) (words : DigestWords) => joinedShake (exteriorShakeTable keys ext) words
  let resume := fun t : ShakeCache => simulateQ (Signing.Table.fixed (fun x => (t x).getD 0)) source
  have hcollect := exteriorShakeTable_lazy_exterior_first collect keys
    ((allQueriesSatisfy_possibleQueryKeys collect).mono covers)
  change _ =ᵈ (simulateQ randomOracle (collectShake addresses empty)).run' ⟨empty⟩ at hcollect
  rw [collectShake_lazy] at hcollect
  have lifted := hcollect.bind_left resume
  simp only [bind_assoc, bind_map_left] at lifted
  refine EvalDistEq.trans ?_ (lifted.trans (Signing.Table.fixedTableFrom (fun _ => $ᵗ Prefix128) source addresses 0 empty reach))
  apply _root_.EvalDistEq.bind_right
  intro ext
  apply _root_.EvalDistEq.bind_right
  intro words
  rw [← remainingShake_fixed P (table ext words) cache]
  have agree := fixedShake_agree source addresses reach (table ext words)
    (fun x => ((run collect (table ext words)) x).getD 0) (by
      intro k hk
      have found := collectShake_fixed addresses empty (table ext words) (by simp [empty]) k (Or.inl hk)
      simp only [collect, found, Option.getD_some])
  rw [agree]
  rfl

variable {G1 Out State Nonce : Type} {limbs L : Nat} {cfg : TransferConfig}
variable [SampleableType Nonce]

/-- The original authenticated bit on two independent lazy public tables
has the exact law of the numerically bounded exterior-presampled experiment.
The two executions share the actual issuer, request, retained byte read and
original signing-log check. -/
theorem randomProvisionedRead_lazyPublic_law
    (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (read : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (cache : Cache) :
    let mixed := mixedRandomProvisionedRead payload issuers read width signedIndex pre wallet
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let ext := $ᵗ (↥keys → Prefix128)
      let actual := liftComp ext Raw >>= fun table =>
        randomProvisionedRead payload issuers read width (exteriorShakeTable keys table) signedIndex pre wallet
      (Prod.fst <$> runPublic actual cache) =ᵈ runMixedPublic mixed cache := by
  intro mixed
  obtain ⟨ft,law⟩ := mixedPublic_lazyShakeLaw mixed cache
  refine ⟨ft, fun keys incl => ?_⟩
  intro ext actual
  unfold actual
  rw [runPublic_independent_prelude]
  refine EvalDistEq.trans ?_ (law keys incl)
  apply _root_.EvalDistEq.bind_right
  intro table
  exact randomProvisionedRead_mixed_law payload issuers read width signedIndex pre wallet (exteriorShakeTable keys table) cache

/-- For schema-dependent provisioning and verification the original accepted
bit still uses the registered SHA reply. Exterior SHAKE can be presampled
independently after this SHA read on one common finite footprint. -/
theorem randomProvisionedRead_registeredSchema_law
    (address : ByteArray) (payload : BindingDigest → ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (read : BindingDigest → ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : BindingDigest → ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client Out) :
    let mixed := fun d => mixedRandomProvisionedRead (payload d) issuers (read d) width signedIndex (pre d) (wallet d)
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ BindingDigest) >>= fun d =>
        let exterior := ($ᵗ (↥keys → Prefix128))
        let actual := liftComp exterior Raw >>= fun table =>
          randomProvisionedRead (payload d) issuers (read d) width (exteriorShakeTable keys table)
            signedIndex (pre d) (wallet d)
        Prod.fst <$> runPublic actual (Function.update (fun _ => none) address (some d)))
      =ᵈ runMixedPublic (MixedPublicReads.query (.inl (.inr address)) >>= mixed) (fun _ => none) := by
  intro mixed
  let initial (d : BindingDigest) : Cache := Function.update (fun _ => none) address (some d)
  let single := fun (d : BindingDigest) (keys : Finset ByteArray) =>
    (Prod.fst <$> runPublic (liftComp ($ᵗ (↥keys → Prefix128)) Raw >>= fun table =>
      randomProvisionedRead (payload d) issuers (read d) width (exteriorShakeTable keys table)
        signedIndex (pre d) (wallet d)) (initial d)) =ᵈ runMixedPublic (mixed d) (initial d)
  have law (d : BindingDigest) : ∃ footprint : Finset ByteArray, ∀ keys, footprint ⊆ keys → single d keys :=
    randomProvisionedRead_lazyPublic_law (payload d) issuers (read d) width signedIndex (pre d) (wallet d) (initial d)
  obtain ⟨ft, covers⟩ := commonEnrollmentFootprint single law
  refine ⟨ft, fun keys incl => ?_⟩
  rw [runMixedPublic_registerSchema_first]
  apply _root_.EvalDistEq.bind_right
  intro d
  exact covers keys incl d

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
