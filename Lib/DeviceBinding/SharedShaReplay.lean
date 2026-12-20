-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayAddresses
import DeviceBinding.SharedShaAdaptive
import DeviceBinding.InnerDigestNativeOpen
import DeviceBinding.SigningDigestAccess

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

abbrev Physical := Signing.SigningSpec P256Scalar ByteArray
abbrev SigningLog := Signing.Log P256Scalar ByteArray
abbrev ScalarPort := InnerDigestNative.ScalarKey →ₒ Nat
abbrev ShakePort := ByteArray →ₒ Prefix128
abbrev ReplayAux := (InnerDigestNative.DigestPort + ScalarPort) + ShakePort
abbrev Client := Physical + ReplayAux
abbrev Marked := Raw + ScalarPort

def sha (key : ByteArray) : OracleComp Client BindingDigest := Client.query (.inr (.inl (.inl key)))

def scalar (key : InnerDigestNative.ScalarKey) : OracleComp Client Nat := Client.query (.inr (.inl (.inr key)))

/-- SHAKE answers are 128-bit little-endian words, so bit zero is the first
protocol bit. Its oracle is independent of the raw SHA-256 table. -/
def shake128 (key : ByteArray) : OracleComp Client Prefix128 := Client.query (.inr (.inr key))

def sign (msg : ByteArray) : OracleComp Client (Option (Signing.Signature P256Scalar)) :=
  Client.query (.inl (.inr msg))

/-- Registered scalar and device XMD both expand into calls to `sha`. Scalar
calls retain a marker until `lowerRaw`, for the registered-scalar comparison. -/
def derivation (call : DerivationCall) : OracleComp Client FieldWord :=
  match call with
  | .sha256 bytes => prefixWord (by decide : 256 ≤ 384) <$> sha bytes
  | .shake128 bytes => prefixWord (by decide : 128 ≤ 384) <$> shake128 bytes
  | .xmd bytes dst => simulateQ (fun t => match t with
      | .inl n => Client.query (.inl (.inl n))
      | .inr key => sha key) (nativeExpand bytes dst)

/-- Interpret the actual signed-prover source, leaving digest calls and
physical signing in the client. Continuations receive the real primitive
answers, including on adaptively chosen addresses. -/
def sourceImpl {limbs reps : Nat} : QueryImpl (InnerDigestNative.Source limbs reps) (OracleComp Client)
  | .inl (.inl (.inl (.inl n))) => Client.query (.inl (.inl n))
  | .inl (.inl (.inl (.inr msg))) => sha msg
  | .inl (.inl (.inr (digest, tail))) => sha (bindingAddress digest (BindingTail.toBytes limbs reps tail))
  | .inl (.inr msg) => sign msg
  | .inr (.inl key) => scalar key
  | .inr (.inr (digest, addr)) => derivation (derivationAddress digest addr)

def source {limbs reps : Nat} {Out : Type} (P : OracleComp (InnerDigestNative.Source limbs reps) Out) :
    OracleComp Client Out := simulateQ sourceImpl P

private def rawInMarked {Out : Type} (P : OracleComp Raw Out) : OracleComp Marked Out :=
  Signing.ReplayAuxiliary.embed P

private noncomputable def compileImpl (secret : P256Scalar) (shake : ByteArray → Prefix128) :
    QueryImpl Client (StateT SigningLog (OracleComp Marked))
  | .inl t => fun log => rawInMarked
      ((Signing.DigestReplay.impl p256XModOrder p256Generator InnerDigestSigning.p256Representative secret t).run log)
  | .inr (.inl (.inl key)) => StateT.lift (Marked.query (.inl (.inr key)))
  | .inr (.inl (.inr key)) => StateT.lift (Marked.query (.inr key))
  | .inr (.inr key) => pure (shake key)

/-- Lower the physical signer through the existing digest-backed signing
handler. Old and new successful signatures are retained in its physical log.
Only SHAKE is supplied as a separate fixed oracle. -/
noncomputable def compileMarked {Out : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client Out) (log : SigningLog) : OracleComp Marked (Out × SigningLog) :=
  (simulateQ (compileImpl secret shake) P).run log

def lowerRaw {Out : Type} (P : OracleComp Marked Out) : OracleComp Raw Out :=
  simulateQ (fun t => match t with
    | .inl t => Raw.query t
    | .inr (dst, text) => bbsScalarView <$> nativeExpand text dst) P

/-- Execute the entire physical client on one lazy SHA-256 table. The output
retains the signing log and final table for adaptive observers. -/
noncomputable def runClient {Out : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client Out) (log : SigningLog) (table : Cache) :
    ProbComp ((Out × SigningLog) × Cache) :=
  runPublic (lowerRaw (compileMarked secret shake P log)) table

theorem compileMarked_bind {A B : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (next : A → OracleComp Client B) (log : SigningLog) :
    compileMarked secret shake (P >>= next) log =
      (compileMarked secret shake P log >>= fun z => compileMarked secret shake (next z.1) z.2) := by
  simp only [compileMarked, simulateQ_bind, StateT.run_bind]

theorem runClient_bind {A B : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (next : A → OracleComp Client B) (log : SigningLog) (table : Cache) :
    runClient secret shake (P >>= next) log table =
      (runClient secret shake P log table >>= fun z => runClient secret shake (next z.1.1) z.1.2 z.2) := by
  simp only [runClient, compileMarked_bind, lowerRaw, runPublic, simulateQ_bind, StateT.run_bind]

theorem compile_sha (secret : P256Scalar) (shake : ByteArray → Prefix128) (key : ByteArray)
    (log : SigningLog) :
    compileMarked secret shake (sha key) log =
      (fun d => (d, log)) <$> (Marked.query (.inl (.inr key)) : OracleComp Marked BindingDigest) := by
  simp [compileMarked, sha, compileImpl, StateT.run_lift]

theorem compile_scalar (secret : P256Scalar) (shake : ByteArray → Prefix128) (key : InnerDigestNative.ScalarKey)
    (log : SigningLog) :
    compileMarked secret shake (scalar key) log =
      (fun w => (w, log)) <$> (Marked.query (.inr key) : OracleComp Marked Nat) := by
  simp [compileMarked, scalar, compileImpl, StateT.run_lift]

theorem compile_sign (secret : P256Scalar) (shake : ByteArray → Prefix128) (msg : ByteArray) (log : SigningLog) :
    compileMarked secret shake (sign msg) log = rawInMarked (do
      let digest ← raw msg
      let reply ← liftComp (Signing.randomizedSign p256XModOrder p256Generator secret
        (InnerDigestSigning.p256Representative digest)) Raw
      pure (reply, (Signing.advanceLog (0, log) msg reply).2)) := by
  rw [compileMarked, sign, simulateQ_spec_query]
  rfl

private theorem raw_step_extends (table : Cache) (t : Raw.Domain) (r : Raw.Range t × Cache)
    (hr : r ∈ support ((Signing.Table.impl (fun _ => $ᵗ BindingDigest) t).run table)) :
    Extends table r.2 := by
  cases t with
  | inl n =>
    change r ∈ support ((fun a => (a, table)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))) at hr
    rw [support_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    exact fun _ _ h => h
  | inr k =>
    cases hs : table k with
    | some a =>
      have he : r = (a, table) := by simpa [Signing.Table.impl, StateT.run, hs] using hr
      subst r
      exact fun _ _ h => h
    | none =>
      have hr' : r ∈ support ((fun a : BindingDigest => (a, Function.update table k (some a))) <$>
          ($ᵗ BindingDigest)) := by
        simp only [Signing.Table.impl, StateT.run, hs] at hr
        exact hr
      rw [support_map] at hr'
      obtain ⟨_, _, rfl⟩ := hr'
      intro key value hv
      have hne : key ≠ k := fun he => by simp [he, hs] at hv
      exact (Function.update_of_ne hne _ _).trans hv

/-- Every adaptive continuation sees an extension of the table it started
with, including entries installed by an earlier call or completed pass. -/
theorem runPublic_extends {Out : Type} (P : OracleComp Raw Out) (table : Cache)
    (z : Out × Cache) (hz : z ∈ support (runPublic P table)) : Extends table z.2 := by
  induction P using OracleComp.inductionOn generalizing table z with
  | pure out =>
    simp only [runPublic, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact fun _ _ h => h
  | query_bind t next ih =>
    simp only [runPublic, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨r, hr, hrest⟩ := hz
    exact fun key value hv => ih r.1 r.2 z hrest key value (raw_step_extends table t r hr key value hv)

theorem runClient_extends {Out : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client Out) (log : SigningLog) (table : Cache) (z : (Out × SigningLog) × Cache)
    (hz : z ∈ support (runClient secret shake P log table)) : Extends table z.2 :=
  runPublic_extends (lowerRaw (compileMarked secret shake P log)) table z hz

/-- The value a direct public call observes remains installed after an
arbitrary physical signing and replay continuation. -/
theorem runClient_observed_sha {Out : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (key : ByteArray) (next : BindingDigest → OracleComp Client Out) (log : SigningLog) (table : Cache)
    (z : ((BindingDigest × Out) × SigningLog) × Cache)
    (hz : z ∈ support (runClient secret shake (do
      let word ← sha key
      let out ← next word
      pure (word, out)) log table)) : z.2 key = some z.1.1.1 := by
  rw [runClient_bind, mem_support_bind_iff] at hz
  obtain ⟨r, hr, hz⟩ := hz
  have hr' : r ∈ support (runPublic ((fun d => (d, log)) <$> raw key) table) := by
    simpa [runClient, compile_sha, lowerRaw, raw] using hr
  have hlo : r.2 key = some r.1.1 := by
    simp only [runPublic, simulateQ_map, StateT.run_map, raw, simulateQ_spec_query, support_map] at hr'
    obtain ⟨s, hs, rfl⟩ := hr'
    cases hk : table key with
    | some d =>
      have he : s = (d, table) := by simpa [Signing.Table.impl, StateT.run, hk] using hs
      simp [he, hk]
    | none =>
      simp only [Signing.Table.impl, StateT.run, hk, support_map] at hs
      obtain ⟨d, _, rfl⟩ := hs
      change Function.update table key (some d) key = some d
      simp
  rw [runClient_bind, mem_support_bind_iff] at hz
  obtain ⟨s, hs, hz⟩ := hz
  have he : z = (((r.1.1, s.1.1), s.1.2), s.2) := by
    simpa [runClient, compileMarked, lowerRaw, runPublic, StateT.run_pure] using hz
  rw [he]
  exact runClient_extends secret shake _ _ _ _ hs key _ hlo

end DeviceBinding.SharedShaReplay
