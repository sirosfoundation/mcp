-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchActual
import DeviceBinding.AnonymousPrefixBudget
import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

/-! Deferred decisions for the recorded public prefix. The actual chronological
query handler retains all replies and draws a canonical word only on its first
read. The free table completing this prefix is independent of its execution. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.ShakeFork
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
variable {A B : Type}

private theorem freshTable (k : BindingDigest) :
    (do let w ← $ᵗ Prefix128
        let d ← drawWords
        pure (Function.update d k w)) =ᵈ drawWords := by
  let : SampleableType DigestWords :=
    @instSampleableTypePiFintype BindingDigest inferInstance Prefix128 inferInstance
  apply EvalDistEq.of_evalDist_eq
  simpa only [drawWords, id_eq, bind_pure] using
    (OracleComp.evalDist_uniformSample_bind_update_map (D := BindingDigest) (R := Prefix128)
       SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample k id)

private def wordAt (outside : ByteArray → Prefix128) (raw : ByteArray)
    (log : List PrefixHashRead) : ProbComp Prefix128 :=
  match ShakeProjection.readAddress raw with
  | none => pure (outside raw)
  | some _ => match PrefixHashRead.shakeAt raw log with
    | some w => pure w
    | none => $ᵗ Prefix128

private def publicRead (sha : ByteArray → BindingDigest) (outside : ByteArray → Prefix128)
    (log : List PrefixHashRead) : (q : MixedPublicReads.Domain) → ProbComp (MixedPublicReads.Range q)
  | .inl (.inl n) => liftM (unifSpec.query n)
  | .inl (.inr k) => pure (sha k)
  | .inr k => wordAt outside k log

private def partialStep (sha : ByteArray → BindingDigest) (outside : ByteArray → Prefix128) :
    QueryImpl MixedPublicReads (StateT (List PrefixHashRead) ProbComp) :=
  fun q log => (fun r => (r,recordPrefixRead q r log)) <$> publicRead sha outside log q

/-- Run the real prefix coins and store precisely its public reads. The SHA
function and exterior SHAKE words are fixed throughout this execution. -/
def partialPrefix (sha : ByteArray → BindingDigest) (outside : ByteArray → Prefix128)
    (P : OracleComp MixedPublicReads A) (log : List PrefixHashRead) :
    ProbComp (A × List PrefixHashRead) := (simulateQ (partialStep sha outside) P).run log

private theorem partial_query (sha : ByteArray → BindingDigest) (outside : ByteArray → Prefix128)
    (q : MixedPublicReads.Domain) (cont : MixedPublicReads.Range q → OracleComp MixedPublicReads A)
    (log : List PrefixHashRead) :
    partialPrefix sha outside (MixedPublicReads.query q >>= cont) log =
      (publicRead sha outside log q >>= fun r =>
        partialPrefix sha outside (cont r) (recordPrefixRead q r log)) := by
  simp only [partialPrefix, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  change (((fun r => (r,recordPrefixRead q r log)) <$> publicRead sha outside log q) >>= _) = _
  rw [bind_map_left]

private def fullRead (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    (q : MixedPublicReads.Domain) → ProbComp (MixedPublicReads.Range q)
  | .inl (.inl n) => liftM (unifSpec.query n)
  | .inl (.inr k) => pure (sha k)
  | .inr k => pure (shake k)

private theorem fixed_query (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (q : MixedPublicReads.Domain) :
    fixedPublic sha shake (MixedPublicReads.query q) = fullRead sha shake q := by
  rcases q with (n|k)|k <;> simp [fixedPublic, fixedMixedShake, Signing.Table.fixed, Signing.ReplayAuxiliary.resolve, fullRead]

private theorem pin_sha (log : List PrefixHashRead) (addr : ByteArray) (w : BindingDigest) :
    PrefixHashRead.shakeRootAt (.sha addr w :: log) = PrefixHashRead.shakeRootAt log := rfl

private theorem pin_out (log : List PrefixHashRead) (addr : ByteArray) (w : Prefix128)
    (h : ShakeProjection.readAddress addr = none) :
    PrefixHashRead.shakeRootAt (.shake addr w :: log) = PrefixHashRead.shakeRootAt log := by
  funext k
  simp [PrefixHashRead.shakeRootAt, PrefixHashRead.shakeAt, Ne.symm ((ShakeProjection.readAddress_none _).mp h k)]

private theorem pin_new (log : List PrefixHashRead) (k : BindingDigest) (w : Prefix128) :
    PrefixHashRead.shakeRootAt (.shake (ShakeProjection.address k) w :: log) =
      Function.update (PrefixHashRead.shakeRootAt log) k (some w) := by
  funext j
  by_cases eq : j = k
  · subst j
    simp [PrefixHashRead.shakeRootAt, PrefixHashRead.shakeAt]
  · have ne : ShakeProjection.address j ≠ ShakeProjection.address k := fun he =>
      eq (Option.some.inj (by simpa only [ShakeProjection.readAddress_address] using congrArg ShakeProjection.readAddress he))
    simp [PrefixHashRead.shakeRootAt, PrefixHashRead.shakeAt, ne, eq]

private theorem filled_new (prior : BindingDigest → Option Prefix128) (k : BindingDigest)
    (w : Prefix128) (free : DigestWords) (h : prior k = none) :
    filled (Function.update prior k (some w)) free = filled prior (Function.update free k w) := by
  funext j
  by_cases eq : j = k <;> simp_all [filled]

/-- The suffix may depend on the complete registered state, the actual read
history and the full physical SHAKE function. Consequently this equality
also transports events jointly involving the original and a later replay. -/
theorem recordedPrefix_completion (sha : ByteArray → BindingDigest) (outside : ByteArray → Prefix128)
    (P : OracleComp MixedPublicReads A) (log : List PrefixHashRead)
    (suffix : A × List PrefixHashRead → DigestWords → ProbComp B) :
    (do let z ← partialPrefix sha outside P log
        let d ← drawWords
        suffix z (filled (PrefixHashRead.shakeRootAt z.2) d)) =ᵈ
      (do let d ← drawWords
          let table := filled (PrefixHashRead.shakeRootAt log) d
          let z ← fixedPublic sha (joinedShake outside table) (recordPrefixFrom P log)
          suffix z table) := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure a =>
    simp [partialPrefix, recordPrefixFrom, fixedPublic, fixedMixedShake]
  | query_bind q cont ih =>
    rw [partial_query, recordPrefixFrom_query]
    simp only [fixedPublic_bind, fixed_query, bind_assoc]
    refine (OracleComp.EvalDistEq.bind_congr_of_support _ (fun r _ => ih r (recordPrefixRead q r log))).trans ?_
    rcases q with (n|k)|addr
    · exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
    · simp [publicRead, fullRead, recordPrefixRead, pin_sha]
    · cases route : ShakeProjection.readAddress addr with
      | none =>
        simp [publicRead, wordAt, route, fullRead, joinedShake, recordPrefixRead, pin_out _ _ _ route]
      | some k =>
        obtain rfl := (ShakeProjection.readAddress_spec addr k).mp route
        cases hit : PrefixHashRead.shakeRootAt log k with
        | some w =>
          have atRaw : PrefixHashRead.shakeAt (ShakeProjection.address k) log = some w := hit
          have same : Function.update (PrefixHashRead.shakeRootAt log) k (some w) =
              PrefixHashRead.shakeRootAt log := by rw [← hit, Function.update_eq_self]
          simp [publicRead, wordAt, atRaw, fullRead, joinedShake, recordPrefixRead, pin_new,
            same, filled, hit]
        | none =>
          have atRaw : PrefixHashRead.shakeAt (ShakeProjection.address k) log = none := hit
          simp only [publicRead, wordAt, ShakeProjection.readAddress_address, atRaw, fullRead,
            joinedShake, recordPrefixRead, pin_new, filled_new _ _ _ _ hit, pure_bind]
          let next := fun d : DigestWords => do
            let table := filled (PrefixHashRead.shakeRootAt log) d
            let r := d k
            let z ← fixedPublic sha (joinedShake outside table)
              (recordPrefixFrom (cont r) (.shake (ShakeProjection.address k) r :: log))
            suffix z table
          have repl := (freshTable k).bind_left next
          simp only [next, bind_assoc, pure_bind, Function.update_self] at repl
          have read (d : DigestWords) : filled (PrefixHashRead.shakeRootAt log) d k = d k := by simp [filled, hit]
          simp only [read]
          exact repl

end DeviceBinding.AnonymousEnrollment.Search
