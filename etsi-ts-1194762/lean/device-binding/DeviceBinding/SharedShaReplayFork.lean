-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplaySnapshot
import DeviceBinding.SharedShaReplayTarget
import DeviceBinding.SharedShaSigningRead

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd Socket Star CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

def installForkCell (table : Cache) (key : ByteArray) (digest : BindingDigest) : Cache :=
  Function.update table key (some digest)

private theorem install_extends (table : Cache) (key : ByteArray) (digest : BindingDigest)
    (fresh : table key = none) : Extends table (installForkCell table key digest) := by
  intro k word held
  by_cases same : k = key
  · subst k
    rw [fresh] at held
    cases held
  · simpa only [installForkCell, Function.update_of_ne same] using held

private theorem runClient_sha_step (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (key : ByteArray) (log : SigningLog) (table : Cache) :
    runClient secret shake (sha key) log table =
      match table key with
      | some word => pure ((word, log), table)
      | none => (fun word => ((word, log), installForkCell table key word)) <$> ($ᵗ BindingDigest) := by
  simp only [runClient, compile_sha, lowerRaw, runPublic, simulateQ_map, simulateQ_spec_query, StateT.run_map]
  cases h : table key with
  | none =>
    simp [Signing.Table.impl, StateT.run, installForkCell, h, Functor.map_map]
    rfl
  | some word => simp [Signing.Table.impl, StateT.run, h]

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

local notation "Observation" => InnerDigestNative.Observation Out limbs cfg.reps
local notation "Before" => (Out × (Fin 3 → Nat) × BindingDigest)

def beforeBinding (P : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) :
    OracleComp Client Before := do
  let out ← source P
  let scalars ← seqFin (fun i : Fin 3 => scalar (registeredScalarAddress pg v i out))
  let inner ← sha (innerMessage pg v out)
  pure (out, scalars, inner)

def selectedBindingKey (parsed : ParsedBindingTail pg v) (before : Before) : ByteArray :=
  bindingAddress before.2.2 (BindingTail.toBytes limbs cfg.reps (parsed.tail before.1))

def completeBinding (before : Before) (root : BindingDigest) : OracleComp Client Observation := do
  let words ← verifierWords profile limbs cfg.reps root
  pure ⟨before.1, before.2.1, before.2.2, root, words⟩

def afterBinding (parsed : ParsedBindingTail pg v) (before : Before) : OracleComp Client Observation := do
  let root ← sha (selectedBindingKey pg v parsed before)
  completeBinding (profile := profile) (cfg := cfg) before root

/-- This cut is the real selected binding SHA request of the registered verifier.
Its input includes the exact scalar replies and the message digest already read. -/
theorem registeredPass_eq_bindingCut (parsed : ParsedBindingTail pg v)
    (P : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) :
    registeredPass (profile := profile) pg v parsed P =
      (beforeBinding pg v P >>= afterBinding (profile := profile) pg v parsed) := by
  simp only [registeredPass, observe, beforeBinding, afterBinding, completeBinding,
    selectedBindingKey, bind_assoc, pure_bind]

/-- Every actual original callback has a supported snapshot at this exact
cut, including the chronological signing log and cached public addresses
reached by its raw adaptive prefix. -/
theorem registeredPass_binding_snapshot (parsed : ParsedBindingTail pg v) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (P : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out)
    (log : SigningLog) (table : Cache) (obs : (Observation × SigningLog) × Cache)
    (hit : obs ∈ support (runClient secret shake (registeredPass (profile := profile) pg v parsed P) log table)) :
    ∃ snap ∈ support (runClient secret shake (beforeBinding pg v P) log table),
      obs ∈ support (runClient secret shake (afterBinding (profile := profile) pg v parsed snap.1.1) snap.1.2 snap.2) := by
  rwa [registeredPass_eq_bindingCut, runClient_bind, mem_support_bind_iff] at hit

/-- A fresh selected binding query draws the root at this cut, then runs the
actual device derivation callback from the newly installed cell. -/
theorem afterBinding_firstDraw (parsed : ParsedBindingTail pg v) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (before : Before) (log : SigningLog) (table : Cache)
    (fresh : table (selectedBindingKey pg v parsed before) = none) :
    runClient secret shake (afterBinding (profile := profile) pg v parsed before) log table =
      (($ᵗ BindingDigest) >>= fun root =>
        runClient secret shake (completeBinding (profile := profile) (cfg := cfg) before root) log
          (installForkCell table (selectedBindingKey pg v parsed before) root)) := by
  rw [afterBinding, runClient_bind, runClient_sha_step, fresh, bind_map_left]

/-- Insert a selected replacement at the saved first-binding snapshot and
resume the real verifier. All held pre-cut byte replies and the saved
chronological signing log are available unchanged to the resumed callback. -/
theorem afterBinding_firstFork (parsed : ParsedBindingTail pg v) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (physical : ByteArray → BindingDigest)
    (before : Before) (log : SigningLog) (table : Cache) (replacement : BindingDigest)
    (fresh : table (selectedBindingKey pg v parsed before) = none)
    (signer : SigningLogHeld physical table log) :
    let fork := installForkCell table (selectedBindingKey pg v parsed before) replacement
    Extends table fork ∧ SigningLogHeld physical fork log ∧
      runClient secret shake (afterBinding (profile := profile) pg v parsed before) log fork =
        runClient secret shake (completeBinding (profile := profile) (cfg := cfg) before replacement) log fork := by
  dsimp only
  have preserve := install_extends table _ replacement fresh
  refine ⟨preserve, fun entry seen => preserve _ _ (signer entry seen), ?_⟩
  rw [afterBinding, runClient_bind, runClient_sha_step]
  simp [installForkCell]

/-- Each possible replacement is supported by the actual first raw binding
read after a supported original verifier prefix. -/
theorem firstBindingDraw_supported (parsed : ParsedBindingTail pg v) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (P : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out)
    (initialLog : SigningLog) (initial : Cache) (before : Before) (log : SigningLog) (table : Cache)
    (snapshot : ((before,log),table) ∈ support (runClient secret shake (beforeBinding pg v P) initialLog initial))
    (fresh : table (selectedBindingKey pg v parsed before) = none) (root : BindingDigest) :
    let key := selectedBindingKey pg v parsed before
    ((root,log),installForkCell table key root) ∈ support (runClient secret shake
      (beforeBinding pg v P >>= fun state => sha (selectedBindingKey pg v parsed state)) initialLog initial) := by
  dsimp only
  rw [runClient_bind]
  refine (mem_support_bind_iff _ _ _).mpr ⟨((before,log),table),snapshot,?_⟩
  change _ ∈ support (runClient secret shake (sha (selectedBindingKey pg v parsed before)) log table)
  rw [runClient_sha_step, fresh, support_map]
  exact ⟨root, mem_support_uniformSample BindingDigest, rfl⟩

/-- At a supported fresh binding cut, an unrestricted byte-signing query
at the selected address gives a certain digest mismatch on at least one of
two supported branches for any common immutable SHA completion. The
disagreement can already be chosen at the P-256 representative. -/
theorem firstBindingFork_signerMismatch (parsed : ParsedBindingTail pg v) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (targets : TargetKey → Word48) (physical : ByteArray → BindingDigest)
    (P : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out)
    (initialLog : SigningLog) (initial : Cache) (before : Before) (log : SigningLog) (table : Cache)
    (snapshot : ((before,log),table) ∈ support (runClient secret shake (beforeBinding pg v P) initialLog initial))
    (fresh : table (selectedBindingKey pg v parsed before) = none) :
    let key := selectedBindingKey pg v parsed before
    let signNext : OracleComp PublicPhysical Unit :=
      (PublicPhysical.query (.inl (.inr key)) : OracleComp PublicPhysical _) >>= fun _ => pure ()
    ∃ root : BindingDigest, (root = 0 ∨ root = 1) ∧
      ((root,log),installForkCell table key root) ∈ support (runClient secret shake
        (beforeBinding pg v P >>= fun state => sha (selectedBindingKey pg v parsed state)) initialLog initial) ∧
      InnerDigestSigning.p256Representative root ≠ InnerDigestSigning.p256Representative (physical key) ∧
      SigningRead.mismatch readAuthenticationB0 targets physical secret signNext (installForkCell table key root) log = 1 := by
  intro key signNext
  have separated : InnerDigestSigning.p256Representative (0 : BindingDigest) ≠
      InnerDigestSigning.p256Representative (1 : BindingDigest) := by
    intro same
    have vals := congrArg (fun s : P256Scalar => s.val) same
    rw [InnerDigestSigning.p256Representative_val, InnerDigestSigning.p256Representative_val] at vals
    exact (by decide : (0 : BindingDigest).val % p256Order ≠ (1 : BindingDigest).val % p256Order) vals
  obtain ⟨root, which, other⟩ : ∃ root : BindingDigest, (root = 0 ∨ root = 1) ∧
      InnerDigestSigning.p256Representative root ≠ InnerDigestSigning.p256Representative (physical key) := by
    by_cases zero : InnerDigestSigning.p256Representative 0 = InnerDigestSigning.p256Representative (physical key)
    · exact ⟨1, Or.inr rfl, fun one => separated (zero.trans one.symm)⟩
    · exact ⟨0, Or.inl rfl, zero⟩
  refine ⟨root,which,firstBindingDraw_supported pg v parsed secret shake P _ _ _ _ _ snapshot fresh root,other,?_⟩
  have unmarked : readAuthenticationB0 key = none :=
    binding_not_xmd before.2.2 (BindingTail.toBytes limbs cfg.reps (parsed.tail before.1))
  exact SigningRead.mismatch_cached_sign _ _ _ _ key (fun _ => pure ()) _ _ unmarked
    (Function.update_self ..) (fun same => other (congrArg InnerDigestSigning.p256Representative same))

end DeviceBinding.SharedShaReplay
