-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayRegistered

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd Socket Star CanonicalFourSlot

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

private theorem seqFin_held {A : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    {n : Nat} (P : Fin n → OracleComp Client A) (R : Fin n → A → Cache → Prop)
    (stable : ∀ i value before after, R i value before → Extends before after → R i value after)
    (point : ∀ i log cache z, z ∈ support (runClient secret shake (P i) log cache) → R i z.1.1 z.2)
    (log : SigningLog) (cache : Cache) (z : ((Fin n → A) × SigningLog) × Cache)
    (hit : z ∈ support (runClient secret shake (seqFin P) log cache)) :
    ∀ i, R i (z.1.1 i) z.2 := by
  induction n generalizing log cache with
  | zero =>
    intro i
    exact i.elim0
  | succ n ih =>
    rw [seqFin, runClient_bind, mem_support_bind_iff] at hit
    obtain ⟨head, hh, ht⟩ := hit
    rw [runClient_bind_pure, support_map] at ht
    obtain ⟨tail, ht, rfl⟩ := ht
    have retain : Extends head.2 tail.2 := runClient_extends secret shake _ _ _ tail ht
    have rest := ih (fun i => P i.succ) (fun i => R i.succ)
      (fun i => stable i.succ) (fun i => point i.succ) _ _ _ ht
    exact Fin.cases (stable 0 _ _ _ (point 0 _ _ _ hh) retain) rest

/-- At each registered transfer address the observed 384-bit verifier word
is the padded physical SHA-256 reply. -/
def TransferHeld {limbs reps : Nat} (cache : Cache) (digest : BindingDigest)
    (j : Fin limbs) (t : Fin reps) (word : FieldWord) : Prop :=
  ∃ direct : BindingDigest, cache (transferAddress digest j t) = some direct ∧
    word = prefixWord (by decide : 256 ≤ 384) direct

theorem TransferHeld.extends {limbs reps : Nat} {cache after : Cache} {digest : BindingDigest}
    {j : Fin limbs} {t : Fin reps} {word : FieldWord}
    (h : TransferHeld cache digest j t word) (more : Extends cache after) : TransferHeld after digest j t word := by
  obtain ⟨direct, held, same⟩ := h
  exact ⟨direct, more _ _ held, same⟩

private theorem transfer_read {limbs reps : Nat} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (digest : BindingDigest) (j : Fin limbs) (t : Fin reps) (log : SigningLog) (cache : Cache)
    (z : (FieldWord × SigningLog) × Cache)
    (hit : z ∈ support (runClient secret shake (derivation (derivationAddress digest (.inl (j, t)))) log cache)) :
    TransferHeld z.2 digest j t z.1.1 := by
  simp only [derivationAddress, derivation, map_eq_bind_pure_comp] at hit
  obtain ⟨word, log', cache', _, held, hp⟩ := direct_read _ _ _ _ _ _ _ hit
  rw [Function.comp_apply, runClient_pure, support_pure, Set.mem_singleton_iff] at hp
  subst z
  exact ⟨word, held, rfl⟩

private theorem transferSeq_held (limbs reps : Nat)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (digest : BindingDigest)
    (log : SigningLog) (cache : Cache) (z : (((Fin limbs → Fin reps → FieldWord) × SigningLog) × Cache))
    (h : z ∈ support (runClient secret shake
      (seqFin (fun j : Fin limbs => seqFin (fun t : Fin reps =>
        derivation (derivationAddress digest (.inl (j, t)))))) log cache)) :
    ∀ j t, TransferHeld z.2 digest j t (z.1.1 j t) := by
  refine seqFin_held secret shake _ (fun j words cache => ∀ t, TransferHeld cache digest j t (words t)) ?_ ?_ log cache z h
  · intro j words before after held more t
    exact (held t).extends more
  · intro j log cache z hz
    exact seqFin_held secret shake _ (fun t word cache => TransferHeld cache digest j t word)
      (fun _ _ _ _ held more => held.extends more) (fun t l c result => transfer_read secret shake digest j t l c result)
      log cache z hz

theorem verifierWords_sha_held (profile : Profile) (limbs reps : Nat)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (digest : BindingDigest)
    (log : SigningLog) (cache : Cache) (z : (RawDeviceDerivations limbs reps × SigningLog) × Cache)
    (h : z ∈ support (runClient secret shake (verifierWords profile limbs reps digest) log cache)) :
    XmdHeld z.2 (onCurveText digest) (deviceFieldDST 0) (z.1.1 (.inr (.inl ()))) ∧
      ∀ j t, TransferHeld z.2 digest j t (z.1.1 (.inl (j, t))) := by
  rw [verifierWords, runClient_bind, mem_support_bind_iff] at h
  obtain ⟨transfers, hTransfer, h⟩ := h
  have transferWords := transferSeq_held limbs reps secret shake digest log cache transfers hTransfer
  have preserveTransfers : Extends transfers.2 z.2 :=
    runClient_extends secret shake _ _ transfers.2 z h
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
    exact ⟨hXmd.extends preserve, fun j t => (transferWords j t).extends preserveTransfers⟩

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
  refine ⟨rfl, hDeriv _ _ (hMsgToRoot _ _ hInner), ?_, (verifierWords_sha_held _ _ _ _ _ _ _ _ _ hw).1⟩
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

/-- Each observed transfer entry is the high configured number of bits of
the word actually read at its registered physical SHA address. The replay
and verification code both use the same limb-major address encoding. -/
theorem registeredPass_transfer_prefix (parsed : ParsedBindingTail pg v) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (valid : cfg.Valid)
    (P : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out)
    (log : SigningLog) (cache : Cache) (z : (Observation × SigningLog) × Cache)
    (hit : z ∈ support (runClient secret shake (registeredPass (profile := profile) pg v parsed P) log cache))
    (j : Fin limbs) (t : Fin cfg.reps) :
    ∃ word : BindingDigest, z.2 (transferAddress z.1.1.binding j t) = some word ∧
      ((projectDeviceTuple profile limbs cfg.reps cfg.bc
        (valid.challengeMax.trans (by decide)) (z.1.1.binding, z.1.1.words)).2.transfer j t).val =
        word.val / 2 ^ (256 - cfg.bc) := by
  rw [registeredPass, runClient_bind, mem_support_bind_iff] at hit
  obtain ⟨prover, _, h⟩ := hit
  rw [observe, runClient_bind, mem_support_bind_iff] at h
  obtain ⟨scanned, _, h⟩ := h
  obtain ⟨inner, _, _, _, _, h⟩ := direct_read _ _ _ _ _ _ _ h
  obtain ⟨root, _, _, _, _, h⟩ := direct_read _ _ _ _ _ _ _ h
  rw [runClient_bind_pure, support_map] at h
  obtain ⟨words, hw, rfl⟩ := h
  obtain ⟨word, held, same⟩ := (verifierWords_sha_held _ _ _ _ _ _ _ _ words hw).2 j t
  refine ⟨word, held, ?_⟩
  have enoughWidth : cfg.bc ≤ 384 := valid.challengeMax.trans (by decide)
  change ((splitRawWord cfg.bc enoughWidth (words.1.1 (.inl (j, t)))).1).val = _
  rw [same]
  exact transferPrefix_value cfg.bc (valid.challengeMax.trans (by decide)) word

/-- An earlier arbitrary public SHA request at the eventual registered
transfer address supplies this entry's verifier bits. This equality uses
the actual original raw pre-read and the observed binding digest. -/
theorem registeredPass_preRead_transfer_prefix (parsed : ParsedBindingTail pg v) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (valid : cfg.Valid)
    (P : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out)
    (log : SigningLog) (cache : Cache) (z : (Observation × SigningLog) × Cache)
    (hit : z ∈ support (runClient secret shake (registeredPass (profile := profile) pg v parsed P) log cache))
    (j : Fin limbs) (t : Fin cfg.reps) (word : BindingDigest)
    (prior : cache (transferAddress z.1.1.binding j t) = some word) :
    ((projectDeviceTuple profile limbs cfg.reps cfg.bc
      (valid.challengeMax.trans (by decide)) (z.1.1.binding, z.1.1.words)).2.transfer j t).val =
      word.val / 2 ^ (256 - cfg.bc) := by
  obtain ⟨seen, seenCell, h⟩ :=
    registeredPass_transfer_prefix (profile := profile) pg v parsed secret shake valid P log cache z hit j t
  have priorCell := runClient_extends secret shake _ _ _ _ hit _ _ prior
  have same := Option.some.inj (seenCell.symm.trans priorCell)
  simpa only [same] using h

/-- A direct public read before the prover and verifier serves the same
transfer word when its bytes are the eventual registered address. -/
theorem registeredPass_publicPrefix_transfer (parsed : ParsedBindingTail pg v) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (valid : cfg.Valid)
    (key : ByteArray) (P : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out)
    (log : SigningLog) (cache : Cache) (z : ((BindingDigest × Observation) × SigningLog) × Cache)
    (hit : z ∈ support (runClient secret shake (do
      let word ← sha key
      let obs ← registeredPass (profile := profile) pg v parsed P
      pure (word, obs)) log cache))
    (j : Fin limbs) (t : Fin cfg.reps) (address : key = transferAddress z.1.1.2.binding j t) :
    ((projectDeviceTuple profile limbs cfg.reps cfg.bc
      (valid.challengeMax.trans (by decide)) (z.1.1.2.binding, z.1.1.2.words)).2.transfer j t).val =
      z.1.1.1.val / 2 ^ (256 - cfg.bc) := by
  obtain ⟨word, log', cache', _, held, h⟩ := direct_read _ _ _ _ _ _ _ hit
  rw [runClient_bind_pure, support_map] at h
  obtain ⟨observed, ho, rfl⟩ := h
  exact registeredPass_preRead_transfer_prefix (profile := profile) pg v parsed secret shake valid P log' cache'
    observed ho j t word (address ▸ held)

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
