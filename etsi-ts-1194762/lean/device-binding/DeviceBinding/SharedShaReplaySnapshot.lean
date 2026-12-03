-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayRegistered

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

private theorem runClient_pure {A : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (out : A) (log : SigningLog) (cache : Cache) :
    runClient secret shake (pure out) log cache = pure ((out, log), cache) := by
  simp [runClient, compileMarked, lowerRaw, runPublic, StateT.run_pure]

private theorem runClient_bind_pure {A B : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (f : A → B) (log : SigningLog) (cache : Cache) :
    runClient secret shake (P >>= fun a => pure (f a)) log cache =
      (fun z => ((f z.1.1, z.1.2), z.2)) <$> runClient secret shake P log cache := by
  rw [runClient_bind, map_eq_bind_pure_comp]
  exact bind_congr fun z => runClient_pure secret shake (f z.1.1) z.1.2 z.2

private theorem direct_read {A : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (key : ByteArray) (next : BindingDigest → OracleComp Client A)
    (log : SigningLog) (cache : Cache) (z : (A × SigningLog) × Cache)
    (hit : z ∈ support (runClient secret shake (sha key >>= next) log cache)) :
    ∃ word log' cache', Extends cache cache' ∧ cache' key = some word ∧
      z ∈ support (runClient secret shake (next word) log' cache') := by
  rw [runClient_bind, mem_support_bind_iff] at hit
  obtain ⟨step, hStep, hNext⟩ := hit
  refine ⟨step.1.1, step.1.2, step.2, runClient_extends secret shake _ _ _ _ hStep, ?_, hNext⟩
  have read : step ∈ support (runPublic ((fun d => (d, log)) <$> raw key) cache) := by
    simpa [runClient, compile_sha, lowerRaw, raw] using hStep
  simp only [runPublic, simulateQ_map, StateT.run_map, raw, simulateQ_spec_query, support_map] at read
  obtain ⟨r, hr, rfl⟩ := read
  cases h : cache key with
  | none =>
    simp only [Signing.Table.impl, StateT.run, h, support_map] at hr
    obtain ⟨word, _, rfl⟩ := hr
    exact Function.update_self ..
  | some word =>
    have hr' : r = (word, cache) := by simpa [Signing.Table.impl, StateT.run, h] using hr
    simpa [hr'] using h

/-- The three actual byte-addressed replies determining an observed XMD
word, including the dependencies of the two adaptive block addresses. -/
def XmdHeld (cache : Cache) (msg dst : ByteArray) (word : FieldWord) : Prop :=
  ∃ b0 b1 b2 : BindingDigest,
    cache (b0Key msg dst) = some b0 ∧ cache (blockKey b0.val 1 dst) = some b1 ∧
    cache (blockKey (b0.val ^^^ b1.val) 2 dst) = some b2 ∧ word = toFieldWord (output b1 b2)

theorem XmdHeld.extends {cache after : Cache} {msg dst : ByteArray} {word : FieldWord}
    (h : XmdHeld cache msg dst word) (more : Extends cache after) : XmdHeld after msg dst word := by
  obtain ⟨b0, b1, b2, h0, h1, h2, hout⟩ := h
  exact ⟨b0, b1, b2, more _ _ h0, more _ _ h1, more _ _ h2, hout⟩

theorem XmdHeld.unique {cache : Cache} {msg dst : ByteArray} {left right : FieldWord}
    (hLeft : XmdHeld cache msg dst left) (hRight : XmdHeld cache msg dst right) : left = right := by
  obtain ⟨b0, b1, b2, h0, h1, h2, hout⟩ := hLeft
  obtain ⟨c0, c1, c2, g0, g1, g2, gout⟩ := hRight
  have e0 := Option.some.inj (h0.symm.trans g0)
  subst c0
  have e1 := Option.some.inj (h1.symm.trans g1)
  subst c1
  have e2 := Option.some.inj (h2.symm.trans g2)
  subst c2
  exact hout.trans gout.symm

private theorem xmd_read {A : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (msg dst : ByteArray) (next : FieldWord → OracleComp Client A)
    (log : SigningLog) (cache : Cache) (z : (A × SigningLog) × Cache)
    (hit : z ∈ support (runClient secret shake (derivation (.xmd msg dst) >>= next) log cache)) :
    ∃ word log' cache', XmdHeld cache' msg dst word ∧
      z ∈ support (runClient secret shake (next word) log' cache') := by
  simp only [derivation, nativeExpand, expand, simulateQ_bind, simulateQ_spec_query,
    raw, simulateQ_pure, map_bind, map_pure, bind_assoc, pure_bind] at hit
  obtain ⟨b0, _, _, _, h0, h⟩ := direct_read _ _ _ _ _ _ _ hit
  obtain ⟨b1, _, _, more1, h1, h⟩ := direct_read _ _ _ _ _ _ _ h
  obtain ⟨b2, log', cache', more2, h2, h⟩ := direct_read _ _ _ _ _ _ _ h
  exact ⟨_, log', cache', ⟨b0, b1, b2, more2 _ _ (more1 _ _ h0), more2 _ _ h1, h2, rfl⟩, h⟩

def onCurveText (digest : BindingDigest) : ByteArray :=
  frame (deviceDST "on-curve-challenge") (digestFields digest)

private theorem verifierWords_onCurve_held (profile : Profile) (limbs reps : Nat)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (digest : BindingDigest)
    (log : SigningLog) (cache : Cache) (z : (RawDeviceDerivations limbs reps × SigningLog) × Cache)
    (h : z ∈ support (runClient secret shake (verifierWords profile limbs reps digest) log cache)) :
    XmdHeld z.2 (onCurveText digest) (deviceFieldDST 0) (z.1.1 (.inr (.inl ()))) := by
  rw [verifierWords, runClient_bind, mem_support_bind_iff] at h
  obtain ⟨transfers, _, h⟩ := h
  rw [runClient_bind, mem_support_bind_iff] at h
  obtain ⟨bits, _, h⟩ := h
  cases profile
  case' sharedBit =>
    simp only [pure_bind] at h
  case' separatePA =>
    rw [runClient_bind, mem_support_bind_iff] at h
    obtain ⟨pa, _, h⟩ := h
  all_goals
    obtain ⟨onCurve, curveLog, curveCache, hXmd, h⟩ := xmd_read _ _ (onCurveText digest) (deviceFieldDST 0) _ _ _ z h
    rw [runClient_bind_pure, support_map] at h
    obtain ⟨link, hl, rfl⟩ := h
    have preserve : Extends curveCache link.2 :=
      runClient_extends secret shake _ curveLog curveCache link hl
    exact hXmd.extends preserve

section Registered

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

local notation "Observation" => InnerDigestNative.Observation Out limbs cfg.reps

/-- The actual registered observer retains the unsigned message word, the
binding root under that word, and all three on-curve XMD cells. -/
theorem observe_device_cells_held (parsed : ParsedBindingTail pg v) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (out : Out) (log : SigningLog) (cache : Cache)
    (z : (Observation × SigningLog) × Cache)
    (hit : z ∈ support (runClient secret shake (observe (profile := profile) pg v parsed out) log cache)) :
    z.1.1.output = out ∧ z.2 (innerMessage pg v out) = some z.1.1.inner ∧
      z.2 (bindingAddress z.1.1.inner (v.device.first out).val) = some z.1.1.binding ∧
      XmdHeld z.2 (onCurveText z.1.1.binding) (deviceFieldDST 0) (z.1.1.words (.inr (.inl ()))) := by
  rw [observe, runClient_bind, mem_support_bind_iff] at hit
  obtain ⟨scanned, _, hScan⟩ := hit
  obtain ⟨inner, msgLog, msgCache, _, hInner, hMsg⟩ := direct_read _ _ _ _ _ _ _ hScan
  obtain ⟨root, rootLog, rootCache, hMsgToRoot, hRoot, hWords⟩ := direct_read _ _ _ _ _ _ _ hMsg
  rw [runClient_bind_pure, support_map] at hWords
  obtain ⟨words, hw, rfl⟩ := hWords
  have hDeriv := runClient_extends secret shake _ _ _ _ hw
  have hBinding := hDeriv _ _ hRoot
  refine ⟨rfl, hDeriv _ _ (hMsgToRoot _ _ hInner), ?_, verifierWords_onCurve_held _ _ _ _ _ _ _ _ _ hw⟩
  simpa only [observed_binding_address pg v parsed inner out] using hBinding

/-- Starting with the real prover program, the verifier uses its output and
keeps the actual selected root and message in the same primitive table. -/
theorem registeredPass_device_cells_held (parsed : ParsedBindingTail pg v) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (P : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out)
    (log : SigningLog) (cache : Cache) (z : (Observation × SigningLog) × Cache)
    (hit : z ∈ support (runClient secret shake (registeredPass (profile := profile) pg v parsed P) log cache)) :
    z.2 (innerMessage pg v z.1.1.output) = some z.1.1.inner ∧
      z.2 (bindingAddress z.1.1.inner (v.device.first z.1.1.output).val) = some z.1.1.binding ∧
      XmdHeld z.2 (onCurveText z.1.1.binding) (deviceFieldDST 0) (z.1.1.words (.inr (.inl ()))) := by
  rw [registeredPass, runClient_bind, mem_support_bind_iff] at hit
  obtain ⟨step, _, hs⟩ := hit
  obtain ⟨ho, hi, hr, hc⟩ := observe_device_cells_held (profile := profile) pg v parsed secret shake _ _ _ z hs
  simpa only [ho] using And.intro hi (And.intro hr hc)

/-- Running a replay from the original's completed byte table preserves
the message word, binding root and on-curve word for the same device key. -/
theorem registeredPass_sharedSnapshot_sameDeviceReads (parsed : ParsedBindingTail pg v) (secret : P256Scalar)
    (shake : ByteArray → Prefix128)
    (base child : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out)
    (log : SigningLog) (cache : Cache) (z zr : (Observation × SigningLog) × Cache)
    (original : z ∈ support (runClient secret shake
      (registeredPass (profile := profile) pg v parsed base) log cache))
    (replay : zr ∈ support (runClient secret shake
      (registeredPass (profile := profile) pg v parsed child) z.1.2 z.2))
    (sameMessage : innerMessage pg v z.1.1.output = innerMessage pg v zr.1.1.output)
    (sameFirst : (v.device.first z.1.1.output).val = (v.device.first zr.1.1.output).val) :
    z.1.1.inner = zr.1.1.inner ∧ z.1.1.binding = zr.1.1.binding ∧
      z.1.1.words (.inr (.inl ())) = zr.1.1.words (.inr (.inl ())) := by
  obtain ⟨baseInner, baseRoot, baseCurve⟩ := registeredPass_device_cells_held
    (profile := profile) pg v parsed secret shake base log cache z original
  obtain ⟨childInner, childRoot, childCurve⟩ := registeredPass_device_cells_held
    (profile := profile) pg v parsed secret shake child z.1.2 z.2 zr replay
  have preserve := runClient_extends secret shake _ _ _ _ replay
  have hi := preserve _ _ baseInner
  rw [sameMessage, childInner] at hi
  have innerEq := Option.some.inj hi.symm
  have hr := preserve _ _ baseRoot
  rw [innerEq, sameFirst, childRoot] at hr
  have rootEq := Option.some.inj hr.symm
  have baseCurve' := baseCurve.extends preserve
  rw [rootEq] at baseCurve'
  exact ⟨innerEq, rootEq, baseCurve'.unique childCurve⟩

/-- A physical replay that carries the full original raw cache cannot yield
a compatible device fork at the original logical challenge key. The slot's
required on-curve challenge difference would contradict the cached XMD
word. Positional extraction must restore or change the appropriate cells. -/
theorem registeredPass_sharedSnapshot_noDeviceFork (parsed : ParsedBindingTail pg v) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (valid : cfg.Valid)
    (base child : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out)
    (log : SigningLog) (cache : Cache) (z zr : (Observation × SigningLog) × Cache)
    (original : z ∈ support (runClient secret shake
      (registeredPass (profile := profile) pg v parsed base) log cache))
    (replay : zr ∈ support (runClient secret shake
      (registeredPass (profile := profile) pg v parsed child) z.1.2 z.2))
    (sameKey : keys v.codec v.scalar v.device (Fin.last 3) z.1.1.output =
      keys v.codec v.scalar v.device (Fin.last 3) zr.1.1.output) :
    ¬ Compatible
      (projectDeviceTuple profile limbs cfg.reps cfg.bc
        (valid.challengeMax.trans (by decide)) (z.1.1.binding, z.1.1.words)).2
      (projectDeviceTuple profile limbs cfg.reps cfg.bc
        (valid.challengeMax.trans (by decide)) (zr.1.1.binding, zr.1.1.words)).2 := by
  simp only [keys, Fin.lastCases_last] at sameKey
  obtain ⟨sameMessage, sameFirst⟩ := v.codec.mixedHashIn_inj sameKey
  obtain ⟨_, _, sameCurve⟩ := registeredPass_sharedSnapshot_sameDeviceReads (profile := profile) pg v
    parsed secret shake base child log cache z zr original replay
    (congrArg Subtype.val sameMessage) (congrArg Subtype.val sameFirst)
  intro compat
  exact compat.1 (congrArg fieldChallenge sameCurve)

end Registered

end DeviceBinding.SharedShaReplay
