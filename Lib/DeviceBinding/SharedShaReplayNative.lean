-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayFixed
import DeviceBinding.SharedShaReplayRegistered

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd Socket Star CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

/-- Compute the typed logical root from the actual message digest and binding
preimage. Both calls remain available to a public raw oracle. -/
def readRoot (key : LogicalDeviceKey) : OracleComp Client BindingDigest := do
  let digest ← sha key.1
  sha (bindingAddress digest key.2)

def fixedRoot (shaFn : ByteArray → BindingDigest) (key : LogicalDeviceKey) : BindingDigest :=
  shaFn (bindingAddress (shaFn key.1) key.2)

theorem readRoot_fixed (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (key : LogicalDeviceKey) : fixedClient shaFn shake (readRoot key) = pure (fixedRoot shaFn key) := by
  simp only [fixedClient, readRoot, sha, fixedRoot, simulateQ_bind, simulateQ_spec_query, fixedClientImpl, pure_bind]

theorem lower_sha (secret : P256Scalar) (shake : ByteArray → Prefix128) (key : ByteArray)
    (log : SigningLog) : lowerRaw (compileMarked secret shake (sha key) log) =
      (fun digest => (digest, log)) <$> raw key := by
  simp only [compile_sha, lowerRaw, simulateQ_map, simulateQ_spec_query, raw]
  rfl

theorem readRoot_lowerRaw (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (key : LogicalDeviceKey) (log : SigningLog) :
    lowerRaw (compileMarked secret shake (readRoot key) log) = (do
      let inner ← raw key.1
      let root ← raw (bindingAddress inner key.2)
      pure (root, log)) := by
  rw [readRoot, compileMarked_bind, lowerRaw_bind, lower_sha, bind_map_left]
  apply bind_congr
  intro digest
  rw [lower_sha, map_eq_bind_pure_comp]
  rfl

theorem transfer_lowerRaw {limbs reps : Nat} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (binding : BindingDigest) (j : Fin limbs) (t : Fin reps) (log : SigningLog) :
    lowerRaw (compileMarked secret shake (derivation (derivationAddress binding (.inl (j, t)))) log) = (do
      let word ← raw (transferAddress binding j t)
      pure (prefixWord (by decide : 256 ≤ 384) word, log)) := by
  change lowerRaw (compileMarked secret shake
    (prefixWord (by decide : 256 ≤ 384) <$> sha (transferAddress binding j t)) log) = _
  rw [map_eq_bind_pure_comp, compileMarked_bind, lowerRaw_bind, lower_sha, bind_map_left]
  rfl

private theorem sha_rawBudget (secret : P256Scalar) (shake : ByteArray → Prefix128) (key : ByteArray)
    (log : SigningLog) :
    IsQueryBoundP (lowerRaw (compileMarked secret shake (sha key) log)) (· matches .inr _) 1 := by
  rw [lower_sha, isQueryBoundP_map_iff]
  exact (isQueryBoundP_query_iff _ _ _).2 (fun _ => Nat.one_pos)

/-- A logical root has exactly the two charged raw read sites: inner digest
and outer binding. The budget counts requests, including cache hits. -/
theorem readRoot_rawBudget (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (key : LogicalDeviceKey) (log : SigningLog) :
    IsQueryBoundP (lowerRaw (compileMarked secret shake (readRoot key) log)) (· matches .inr _) 2 := by
  rw [readRoot, compileMarked_bind, lowerRaw_bind]
  exact isQueryBoundP_bind (sha_rawBudget secret shake key.1 log)
    (fun z _ => sha_rawBudget secret shake (bindingAddress z.1 key.2) z.2)

/-- A direct transfer word consumes one raw SHA request and never an external
XMD target word. -/
theorem transfer_rawBudget {limbs reps : Nat} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (binding : BindingDigest) (j : Fin limbs) (t : Fin reps) (log : SigningLog) :
    IsQueryBoundP (lowerRaw (compileMarked secret shake
      (derivation (derivationAddress binding (.inl (j, t)))) log)) (· matches .inr _) 1 := by
  change IsQueryBoundP (lowerRaw (compileMarked secret shake
    (prefixWord (by decide : 256 ≤ 384) <$> sha (transferAddress binding j t)) log)) (· matches .inr _) 1
  rw [map_eq_bind_pure_comp, compileMarked_bind, lowerRaw_bind]
  exact isQueryBoundP_bind (m := 0) (sha_rawBudget secret shake (transferAddress binding j t) log)
    (fun _ _ => isQueryBoundP_pure _ _ _)

/-- Earlier public calls determine subsequent direct reads at the identical
byte address, including when a high-level root or transfer callback has not
yet occurred. -/
theorem runClient_known_sha (secret : P256Scalar) (shake : ByteArray → Prefix128) (key : ByteArray)
    (log : SigningLog) (table : Cache) (digest : BindingDigest) (hit : table key = some digest) :
    runClient secret shake (sha key) log table = pure ((digest, log), table) := by
  rw [runClient, compile_sha]
  have hr : runPublic (raw key) table = pure (digest, table) := by
    simp only [runPublic, raw, simulateQ_spec_query, Signing.Table.impl, StateT.run, hit]
  have hm : runPublic ((fun d => (d, log)) <$> raw key) table =
      (fun z => ((z.1, log), z.2)) <$> runPublic (raw key) table := by
    simp only [runPublic, simulateQ_map, StateT.run_map]
  change runPublic ((fun d => (d, log)) <$> raw key) table = _
  rw [hm, hr, map_pure]

theorem readRoot_cached (secret : P256Scalar) (shake : ByteArray → Prefix128) (key : LogicalDeviceKey)
    (log : SigningLog) (table : Cache) (digest root : BindingDigest)
    (hInner : table key.1 = some digest) (hOuter : table (bindingAddress digest key.2) = some root) :
    runClient secret shake (readRoot key) log table = pure ((root, log), table) := by
  simp only [readRoot, runClient_bind, runClient_known_sha _ _ _ _ _ _ hInner, pure_bind,
    runClient_known_sha _ _ _ _ _ _ hOuter]

theorem transfer_cached {limbs reps : Nat} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (binding word : BindingDigest) (j : Fin limbs) (t : Fin reps) (log : SigningLog) (table : Cache)
    (hit : table (transferAddress binding j t) = some word) :
    runClient secret shake (derivation (derivationAddress binding (.inl (j, t)))) log table =
      pure ((prefixWord (by decide : 256 ≤ 384) word, log), table) := by
  change runClient secret shake (prefixWord (by decide : 256 ≤ 384) <$> sha (transferAddress binding j t)) log table = _
  rw [map_eq_bind_pure_comp, runClient_bind, runClient_known_sha _ _ _ _ _ _ hit, pure_bind]
  rfl

def fixedDerivation (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    DerivationCall → FieldWord
  | .sha256 key => prefixWord (by decide : 256 ≤ 384) (shaFn key)
  | .shake128 key => prefixWord (by decide : 128 ≤ 384) (shake key)
  | .xmd text dst => toFieldWord (fixedExpand shaFn text dst)

theorem derivation_fixed (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (call : DerivationCall) :
    fixedClient shaFn shake (derivation call) = pure (fixedDerivation shaFn shake call) := by
  cases call <;> simp [fixedClient, derivation, fixedDerivation, sha, shake128, fixedClientImpl,
    nativeExpand, expand, raw, fixedExpand]

private theorem fixed_seqFin {A : Type} {n : Nat} (shaFn : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (f : Fin n → OracleComp Client A) (g : Fin n → A)
    (h : ∀ i, fixedClient shaFn shake (f i) = pure (g i)) :
    fixedClient shaFn shake (seqFin f) = pure g := by
  induction n with
  | zero =>
    have hg : (Fin.elim0 : Fin 0 → A) = g := by funext i; exact Fin.elim0 i
    simp only [fixedClient, seqFin, simulateQ_pure, hg]
  | succ n ih =>
    have hg : Fin.cons (g 0) (fun i => g i.succ) = g := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp
    have zero := h 0
    have tail := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    simp only [fixedClient] at zero tail
    simp only [fixedClient, seqFin, simulateQ_bind, simulateQ_pure, zero, pure_bind, tail, hg]

def fixedVerifierWords (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (profile : Profile) (limbs reps : Nat) (digest : BindingDigest) : RawDeviceDerivations limbs reps :=
  let derive := fun addr : DeviceDerivationAddress limbs reps => fixedDerivation shaFn shake (derivationAddress digest addr)
  let pa := match profile with
    | .sharedBit => fun _ : SMRound => 0
    | .separatePA => fun i : SMRound => derive (.inr (.inr (.inr (.inr i))))
  fun
    | .inl (j, t) => derive (.inl (j, t))
    | .inr (.inl ()) => derive (.inr (.inl ()))
    | .inr (.inr (.inl ())) => derive (.inr (.inr (.inl ())))
    | .inr (.inr (.inr (.inl ()))) => derive (.inr (.inr (.inr (.inl ()))))
    | .inr (.inr (.inr (.inr i))) => pa i

/-- Fixing the primitive functions determines all native device challenges.
In particular there is no separate target draw for transfer rows. -/
theorem verifierWords_fixed (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (profile : Profile) (limbs reps : Nat) (digest : BindingDigest) :
    fixedClient shaFn shake (verifierWords profile limbs reps digest) =
      pure (fixedVerifierWords shaFn shake profile limbs reps digest) := by
  have transfers : fixedClient shaFn shake
      (seqFin (fun j : Fin limbs => seqFin (fun t : Fin reps =>
        derivation (derivationAddress digest (.inl (j, t)))))) =
      pure (fun j t => fixedDerivation shaFn shake (derivationAddress digest (.inl (j, t)))) :=
    fixed_seqFin shaFn shake _ _ (fun j => fixed_seqFin shaFn shake _ _ (fun t => derivation_fixed shaFn shake _))
  have pa : fixedClient shaFn shake (seqFin (fun i : SMRound =>
      derivation (derivationAddress digest
        (.inr (.inr (.inr (.inr i))) : DeviceDerivationAddress limbs reps)))) =
      pure (fun i => fixedDerivation shaFn shake (derivationAddress digest
        (.inr (.inr (.inr (.inr i))) : DeviceDerivationAddress limbs reps))) :=
    fixed_seqFin shaFn shake _ _ (fun i => derivation_fixed shaFn shake _)
  have hd := derivation_fixed shaFn shake
  simp only [fixedClient] at transfers pa hd
  cases profile
  · simp only [verifierWords, fixedClient, simulateQ_bind, simulateQ_pure, transfers, hd, pure_bind]
    rfl
  · simp only [verifierWords, fixedClient, simulateQ_bind, simulateQ_pure, transfers, hd, pa, pure_bind]
    rfl

/-- Full typed challenge answer delivered by the coherent device callback. -/
def readDeviceAnswer (profile : Profile) (limbs reps bits : Nat) (h : bits ≤ 384)
    (key : LogicalDeviceKey) : OracleComp Client (DeviceAnswer profile limbs reps bits) := do
  let binding ← readRoot key
  let words ← verifierWords profile limbs reps binding
  pure (projectDeviceTuple profile limbs reps bits h (binding, words))

def fixedDeviceAnswer (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (profile : Profile) (limbs reps bits : Nat) (h : bits ≤ 384) (key : LogicalDeviceKey) :
    DeviceAnswer profile limbs reps bits :=
  let binding := fixedRoot shaFn key
  projectDeviceTuple profile limbs reps bits h (binding, fixedVerifierWords shaFn shake profile limbs reps binding)

theorem readDeviceAnswer_fixed (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (profile : Profile) (limbs reps bits : Nat) (h : bits ≤ 384) (key : LogicalDeviceKey) :
    fixedClient shaFn shake (readDeviceAnswer profile limbs reps bits h key) =
      pure (fixedDeviceAnswer shaFn shake profile limbs reps bits h key) := by
  have hr := readRoot_fixed shaFn shake key
  have hw := verifierWords_fixed shaFn shake profile limbs reps (fixedRoot shaFn key)
  simp only [fixedClient] at hr hw
  simp only [fixedClient, readDeviceAnswer, simulateQ_bind, hr, hw, pure_bind,
    simulateQ_pure, fixedDeviceAnswer]

section Registered

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- Concrete values at the registered scorer, with all scalar and device
XMD calls evaluated from the same raw SHA function as the message and root. -/
noncomputable def fixedObservation (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (parsed : ParsedBindingTail pg v) (out : Out) : InnerDigestNative.Observation Out limbs cfg.reps :=
  let scalars := fun i =>
    let (dst, msg) := registeredScalarAddress pg v i out
    bbsScalarView (toFieldWord (fixedExpand shaFn msg dst))
  let inner := shaFn (innerMessage pg v out)
  let root := shaFn (bindingAddress inner (BindingTail.toBytes limbs cfg.reps (parsed.tail out)))
  ⟨out, scalars, inner, root, fixedVerifierWords shaFn shake profile limbs cfg.reps root⟩

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem observe_fixed (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (parsed : ParsedBindingTail pg v) (out : Out) :
    fixedClient shaFn shake (observe (profile := profile) pg v parsed out) =
      pure (fixedObservation (profile := profile) pg v shaFn shake parsed out) := by
  have hs : fixedClient shaFn shake (seqFin (fun i : Fin 3 => scalar (registeredScalarAddress pg v i out))) =
      pure (fun i => (fixedObservation (profile := profile) pg v shaFn shake parsed out).scalars i) := by
    apply fixed_seqFin
    intro i
    simp only [fixedClient, scalar, simulateQ_spec_query, fixedClientImpl, fixedObservation]
  have hw := verifierWords_fixed shaFn shake profile limbs cfg.reps
  simp only [fixedClient] at hs hw
  simp only [observe, fixedClient, simulateQ_bind, hs, sha, simulateQ_spec_query, fixedClientImpl,
    hw, pure_bind, simulateQ_pure, fixedObservation]

/-- The native registered score equals the corresponding four-slot
acceptance gate when the externally supplied replies agree with each actual
raw observation. This leaves the production of a compatible replay and the
cross-fork table conditions as distinct obligations. -/
theorem registeredScore_eq_setting (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray)
    (obs : InnerDigestNative.Observation Out limbs cfg.reps) (log : SigningLog)
    (replies : Fin 4 → MixedChallenge profile limbs cfg.reps cfg.bc)
    (hScalar : ∀ i : Fin 3, bbsScalarView (replies i.castSucc).1 = obs.scalars i)
    (hDevice : (replies (Fin.last 3)).2 = projectDeviceTuple profile limbs cfg.reps cfg.bc
      (valid.challengeMax.trans (by decide)) (obs.binding, obs.words)) :
    registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce (obs, log) =
      (restrictS (setting (profile := profile) v.codec v.scalar v.device p256_order_annihilates
        (fun _ => InnerDigestSigning.p256Representative obs.inner) pg GT HT v.ok)
        (fun z => (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement z.1)).nonce = nonce ∧
          DeviceRegistrationMatches schemaWidth limbs v.codec.request.params profile cfg ∧
          Signing.MessageFresh log (innerMessage pg v z.1) ∧ v.core.pk ((v.scalar 0).statement z.1) = I.pk k)).accepts
        (obs.output, replies) replies := by
  classical
  let admissible : Out → Prop := fun out =>
    (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement out)).nonce = nonce ∧
      DeviceRegistrationMatches schemaWidth limbs v.codec.request.params profile cfg ∧
      Signing.MessageFresh log (innerMessage pg v out) ∧ v.core.pk ((v.scalar 0).statement out) = I.pk k
  have hNative := setting_restricted_accepts (profile := profile) v.codec v.scalar v.device p256_order_annihilates
    (fun _ => InnerDigestSigning.p256Representative obs.inner) pg GT HT v.ok admissible obs.output replies
  refine Eq.trans ?_ hNative.symm
  unfold registeredScore innerScore
  have hr : (fun i => mixedReply (keys v.codec v.scalar v.device i obs.output) (replies i)) =
      Fin.lastCases (.inr (projectDeviceTuple profile limbs cfg.reps cfg.bc
        (valid.challengeMax.trans (by decide)) (obs.binding, obs.words))) (fun i => .inl (obs.scalars i)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Sum.inr ((replies (Fin.last 3)).2) = Sum.inr _
      exact congrArg Sum.inr hDevice
    · simp [keys, scalarKey, mixedAddress_scalar, mixedReply, hScalar]
  rw [hr]
  rfl

end Registered

end DeviceBinding.SharedShaReplay
