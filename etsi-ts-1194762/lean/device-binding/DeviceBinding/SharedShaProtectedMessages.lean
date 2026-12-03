-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayMessage
import DeviceBinding.SharedShaDirectOutsource
import DeviceBinding.SharedShaReplayFusion

namespace DeviceBinding.SharedShaReplay.ProtectedMessages

open OracleComp OracleSpec SharedShaXmd

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- A decidable region containing every standardized device signing message.
The first octet is the device-message DST length. The lower bound includes
the required verifier and holder nonce widths. -/
def Protected (key : ByteArray) : Prop :=
  128 ≤ key.size ∧ key.data.toList.head? = some 51

instance : DecidablePred Protected := fun key => by unfold Protected; infer_instance

abbrev Message := {key : ByteArray // Protected key}

def route (key : ByteArray) : Option Message :=
  if inDomain : Protected key then some ⟨key, inDomain⟩ else none

theorem route_eq_some {key : ByteArray} {msg : Message} (h : route key = some msg) : msg.val = key := by
  by_cases inDomain : Protected key
  · simp only [route, dite_eq_left inDomain, Option.some.injEq] at h
    exact congrArg Subtype.val h.symm
  · simp [route, inDomain] at h

@[simp] theorem route_message (msg : Message) : route msg.val = some msg := by
  simp [route, msg.property]

theorem route_eq_none {key : ByteArray} (outside : ¬ Protected key) : route key = none := by
  simp [route, outside]

private theorem append_head (left right : ByteArray) (head : UInt8) (h : left.data.toList.head? = some head) :
    (left ++ right).data.toList.head? = some head := by
  rw [ByteArray.data_append, Array.toList_append, List.head?_append_of_ne_nil]
  · exact h
  · intro hn
    simp [hn] at h

private theorem frame_head (dst : ByteArray) (fields : List (String × ByteArray)) (head : UInt8)
    (h : (be 1 dst.size).data.toList.head? = some head) : (frame dst fields).data.toList.head? = some head := by
  unfold frame
  generalize he : be 1 dst.size ++ dst = acc
  have starts : acc.data.toList.head? = some head := he ▸ append_head _ _ _ h
  clear he h
  induction fields generalizing acc with
  | nil => exact starts
  | cons field rem ih =>
      apply ih
      unfold appendField
      repeat apply append_head
      exact starts

theorem deviceMessage_protected (statement nonce holderNonce : ByteArray)
    (hnonce : 16 ≤ nonce.size) (hholder : 32 ≤ holderNonce.size) :
    Protected (deviceMessageAddress statement nonce holderNonce) := by
  refine ⟨?_, frame_head _ _ _ (by decide)⟩
  rw [deviceMessageAddress_size]
  omega

theorem b0_outside (msg dst : ByteArray) : ¬ Protected (b0Key msg dst) := by
  rintro ⟨_, h⟩
  have starts : (b0Key msg dst).data.toList.head? = some 0 := by
    unfold b0Key
    repeat apply append_head
    decide
  rw [starts] at h
  contradiction

theorem seededBlock_outside (seed : Nat) (round : UInt8) (dst : ByteArray) (known : dst ∈ publicXmdTags) :
    ¬ Protected (blockKey seed round dst) := by
  rintro ⟨size, _⟩
  rw [blockKey_size] at size
  have bounds := (registeredBlockSize known).1
  omega

theorem binding_outside (digest : BindingDigest) (tail : DeviceBindingTailBytes) :
    ¬ Protected (bindingAddress digest tail) := by
  rintro ⟨_, starts⟩
  have bindingHead : (bindingAddress digest tail).data.toList.head? = some 61 := by
    unfold bindingAddress
    exact frame_head (deviceDST "hashed-binding-challenge") _ 61 (by decide)
  rw [bindingHead] at starts
  exact (by decide : (61 : UInt8) ≠ 51) (Option.some.inj starts)

theorem transfer_outside {limbs reps : Nat} (digest : BindingDigest) (i : Fin limbs) (t : Fin reps) :
    ¬ Protected (transferAddress digest i t) := by
  rintro ⟨size, _⟩
  rw [transferAddress_size] at size
  omega

theorem challenge_outside {limbs reps : Nat} {key : ByteArray} (changes : ForkChallengeAddress limbs reps key) :
    ¬ Protected key := by
  cases changes with
  | b0 msg dst _ => exact b0_outside msg dst
  | block seed round dst known => exact seededBlock_outside seed round dst known
  | binding digest tail => exact binding_outside digest tail
  | transfer digest i t => exact transfer_outside digest i t

theorem protected_not_b0 {key : ByteArray} (h : Protected key) : readAuthenticationB0 key = none := by
  cases decoded : readAuthenticationB0 key with
  | none => rfl
  | some site =>
      have he := ((readAuthenticationB0_spec key site.1 site.2).mp decoded).2
      exact (b0_outside site.2 site.1 (he ▸ h)).elim

abbrev DigestOracle := Message →ₒ BindingDigest
abbrev World := unifSpec + (DigestOracle + PublicDigestSpec)

/-- The typed signing-message oracle keeps the entire SHA-256 value. The
encoding is the byte address itself and the public router is a left inverse. -/
noncomputable def encodedSha : RandomOracleEncoding DigestOracle ByteArray BindingDigest :=
  RandomOracleEncoding.ofSplit (Tail := fun _ => Unit) Subtype.val route
    (fun {_ _} h => route_eq_some h) (fun msg => by rw [route_message]; rfl)
    (fun _ => { toFun := fun d => (d, ()), invFun := Prod.fst, left_inv := fun _ => rfl,
                right_inv := fun ⟨_, ()⟩ => rfl })

/-- Arbitrary raw byte queries at protected addresses go to the same lazy
oracle that supplies standardized signing messages. All other byte queries
retain their original address in the remainder oracle. -/
def read (key : ByteArray) : OracleComp World BindingDigest :=
  match route key with
  | some msg => World.query (.inr (.inl msg))
  | none => World.query (.inr (.inr key))

@[simp] theorem read_protected (msg : Message) : read msg.val =
    (World.query (.inr (.inl msg)) : OracleComp World BindingDigest) := by
  simp [read]

theorem read_outside {key : ByteArray} (outside : ¬ Protected key) : read key =
    (World.query (.inr (.inr key)) : OracleComp World BindingDigest) := by
  simp [read, route_eq_none outside]

theorem encode_read (key : ByteArray) : simulateQ encodedSha.encodeImpl (read key) = raw key := by
  cases routed : route key with
  | none => rw [read, routed, simulateQ_spec_query]; rfl
  | some msg =>
      rw [read, routed, simulateQ_spec_query]
      have he := route_eq_some routed
      change id <$> (Raw.query (.inr msg.val) : OracleComp Raw BindingDigest) = raw key
      rw [id_map, he]
      rfl

def routeRaw : QueryImpl Raw (OracleComp World)
  | .inl n => World.query (.inl n)
  | .inr key => read key

theorem encode_routed {A : Type} (P : OracleComp Raw A) :
    simulateQ encodedSha.encodeImpl (simulateQ routeRaw P) = P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, ih]
      cases t with
      | inl n => rfl
      | inr key => rw [routeRaw, encode_read]; rfl

theorem protectedWorld_sharedSHA {A : Type} (P : OracleComp World A) :
    (simulateQ encodedSha.singleImpl P).run ∅ =ᵈ (do
      let out ← (simulateQ encodedSha.typedImpl P).run (∅, ∅)
      let cache ← encodedSha.fill out.2
      pure (out.1, cache)) :=
  encodedSha.singleImpl_run_evalDistEq_typedImpl_fill_of_injective Subtype.val_injective P

/-- The protected partition preserves the joint law of any adaptive raw
caller and its full SHA cache. The caller may use all byte addresses. -/
theorem publicRaw_protectedSHA {A : Type} (P : OracleComp Raw A) :
    (fun out => (out.1, (⟨out.2⟩ : PublicDigestSpec.QueryCache))) <$> runPublic P (fun _ => none) =ᵈ (do
      let out ← (simulateQ encodedSha.typedImpl (simulateQ routeRaw P)).run (∅, ∅)
      let cache ← encodedSha.fill out.2
      pure (out.1, cache)) := by
  have ordinary : (fun out => (out.1, (⟨out.2⟩ : PublicDigestSpec.QueryCache))) <$> runPublic P (fun _ => none) =
      (simulateQ PublicDigestSpec.romImpl P).run ∅ := publicDigest_cache P (fun _ => none)
  rw [ordinary, ← encode_routed P, encodedSha.simulateQ_romImpl_simulateQ_encodeImpl, encode_routed P]
  exact protectedWorld_sharedSHA _

private theorem route_coins {A : Type} (P : ProbComp A) :
    simulateQ routeRaw (liftComp P Raw) = liftComp P World := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n next ih =>
      simp only [liftComp_bind, liftComp_liftM_query, simulateQ_bind, ih]
      rfl

/-- A forwarded byte signing request in the actual callback signer uses
exactly `read message` before drawing the signature. It still logs the
original bytes. Public raw reads at the same bytes use `read message` too. -/
theorem liveSigner_read (secret : P256Scalar) (message : ByteArray) (log : SigningLog) :
    simulateQ routeRaw (byteSigningProgram secret (PublicPhysical.query (.inl (.inr message))) log) = (do
      let word ← read message
      let answer ← liftComp (Signing.randomizedSign p256XModOrder p256Generator secret
        (InnerDigestSigning.p256Representative word)) World
      pure (answer, (Signing.advanceLog (0, log) message answer).2)) := by
  have ordinary : byteSigningProgram secret (PublicPhysical.query (.inl (.inr message))) log = (do
      let word ← raw message
      let answer ← liftComp (Signing.randomizedSign p256XModOrder p256Generator secret
        (InnerDigestSigning.p256Representative word)) Raw
      pure (answer, (Signing.advanceLog (0, log) message answer).2)) := by
    rw [byteSigningProgram, simulateQ_spec_query]
    rfl
  rw [ordinary]
  simp only [raw, simulateQ_bind, simulateQ_spec_query, routeRaw, route_coins, simulateQ_pure]

theorem publicCaller_read (secret : P256Scalar) (address : ByteArray) (log : SigningLog) :
    simulateQ routeRaw (byteSigningProgram secret (PublicPhysical.query (.inr address)) log) =
      (fun word => (word, log)) <$> read address := by
  simp only [byteSigningProgram, simulateQ_spec_query]
  change simulateQ routeRaw (StateT.lift (raw address) |>.run log) = _
  simp only [StateT.run_lift, raw]
  rw [map_eq_bind_pure_comp]
  rfl

/-- Exact partition for the complete live byte signer and arbitrary public
observations, with the original byte log and the full physical SHA cache. -/
theorem liveSigner_sharedSHA {A : Type} (secret : P256Scalar) (P : OracleComp PublicPhysical A) (log : SigningLog) :
    let physical := byteSigningProgram secret P log
    (fun out => (out.1, (⟨out.2⟩ : PublicDigestSpec.QueryCache))) <$> runPublic physical (fun _ => none) =ᵈ (do
      let out ← (simulateQ encodedSha.typedImpl (simulateQ routeRaw physical)).run (∅, ∅)
      let cache ← encodedSha.fill out.2
      pure (out.1, cache)) := publicRaw_protectedSHA (byteSigningProgram secret P log)

/-- A read of protected bytes invokes only the persistent protected cache. -/
theorem protectedRead_step (msg : Message) (protectedTable : DigestOracle.QueryCache)
    (ordinary : PublicDigestSpec.QueryCache) :
    (simulateQ encodedSha.typedImpl (read msg.val)).run (protectedTable, ordinary) =
      (fun z => (z.1, (z.2, ordinary))) <$> (DigestOracle.randomOracle msg).run protectedTable := by
  rw [read_protected, simulateQ_spec_query, encodedSha.typedImpl_inr_inl_run]
  rfl

/-- An unprotected read uses only the remainder cache. The protected cache
is passive even if the unprotected address was requested by the signer. -/
theorem unprotectedRead_step {key : ByteArray} (outside : ¬ Protected key)
    (protectedTable : DigestOracle.QueryCache) (ordinary : PublicDigestSpec.QueryCache) :
    (simulateQ encodedSha.typedImpl (read key)).run (protectedTable, ordinary) =
      (fun z => (z.1, (protectedTable, z.2))) <$> (PublicDigestSpec.randomOracle key).run ordinary := by
  rw [read_outside outside, simulateQ_spec_query]
  change (encodedSha.typedHashImpl (.inr key)).run (protectedTable, ordinary) = _
  rw [encodedSha.typedHashImpl_inr_run]
  have routed : encodedSha.route key = none := route_eq_none outside
  rw [routed, map_eq_bind_pure_comp]
  rfl

def standardMessage (statement nonce holderNonce : ByteArray) (hnonce : 16 ≤ nonce.size)
    (hholder : 32 ≤ holderNonce.size) : Message :=
  ⟨deviceMessageAddress statement nonce holderNonce, deviceMessage_protected statement nonce holderNonce hnonce hholder⟩

private theorem typed_coins {A : Type} (P : ProbComp A)
    (state : DigestOracle.QueryCache × PublicDigestSpec.QueryCache) :
    (simulateQ encodedSha.typedImpl (liftComp P World)).run state = (fun a => (a, state)) <$> P := by
  rw [OracleComp.liftComp_eq_liftM]
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t st
  rw [OracleComp.liftComp_query]
  change (simulateQ encodedSha.typedImpl (liftM (World.query (.inl t)) : OracleComp World (unifSpec.Range t))).run st = _
  rw [simulateQ_spec_query, encodedSha.typedImpl_inl_run]
  rfl

/-- The live byte signer consults the protected random-oracle cache even
when a replay starts with a replacement ordinary cache. Its random signing
coins are drawn independently and its chronological log keeps the bytes. -/
theorem liveSigner_protected_run (secret : P256Scalar) (msg : Message) (log : SigningLog)
    (persistent : DigestOracle.QueryCache) (snapshot : PublicDigestSpec.QueryCache) :
    (simulateQ encodedSha.typedImpl (simulateQ routeRaw
      (byteSigningProgram secret (PublicPhysical.query (.inl (.inr msg.val))) log))).run (persistent, snapshot) = (do
      let (word, persistent') ← (DigestOracle.randomOracle msg).run persistent
      let answer ← Signing.randomizedSign p256XModOrder p256Generator secret (InnerDigestSigning.p256Representative word)
      pure ((answer, (Signing.advanceLog (0, log) msg.val answer).2), (persistent', snapshot))) := by
  rw [liveSigner_read, simulateQ_bind, StateT.run_bind, protectedRead_step, bind_map_left]
  refine bind_congr fun z => ?_
  simp only [simulateQ_bind, StateT.run_bind, typed_coins, bind_map_left, simulateQ_pure, StateT.run_pure]

/-- The first live signature at a protected byte address uses one fresh
uniform digest, records it in the persistent cache, and keeps no copy in
the branch-local snapshot. This also applies to every `standardMessage`. -/
theorem liveSigner_protected_fresh (secret : P256Scalar) (msg : Message) (log : SigningLog)
    (persistent : DigestOracle.QueryCache) (snapshot : PublicDigestSpec.QueryCache) (fresh : persistent msg = none) :
    (simulateQ encodedSha.typedImpl (simulateQ routeRaw
      (byteSigningProgram secret (PublicPhysical.query (.inl (.inr msg.val))) log))).run (persistent, snapshot) = (do
      let word ← $ᵗ BindingDigest
      let answer ← Signing.randomizedSign p256XModOrder p256Generator secret (InnerDigestSigning.p256Representative word)
      pure ((answer, (Signing.advanceLog (0, log) msg.val answer).2), (persistent.cacheQuery msg word, snapshot))) := by
  rw [liveSigner_protected_run, randomOracle.run_eq, fresh, bind_assoc]
  simp only [pure_bind]

/-- A later signing call at previously read protected bytes signs the same
digest using fresh signing coins even after replacement of the ordinary
snapshot. A public read uses this same stored digest. -/
theorem liveSigner_protected_cached (secret : P256Scalar) (msg : Message) (log : SigningLog)
    (persistent : DigestOracle.QueryCache) (snapshot : PublicDigestSpec.QueryCache) (word : BindingDigest)
    (cached : persistent msg = some word) :
    (simulateQ encodedSha.typedImpl (simulateQ routeRaw
      (byteSigningProgram secret (PublicPhysical.query (.inl (.inr msg.val))) log))).run (persistent, snapshot) = (do
      let answer ← Signing.randomizedSign p256XModOrder p256Generator secret (InnerDigestSigning.p256Representative word)
      pure ((answer, (Signing.advanceLog (0, log) msg.val answer).2), (persistent, snapshot))) := by
  rw [liveSigner_protected_run, randomOracle.run_eq, cached, pure_bind]

theorem public_protected_cached (msg : Message) (persistent : DigestOracle.QueryCache)
    (snapshot : PublicDigestSpec.QueryCache) (word : BindingDigest) (cached : persistent msg = some word) :
    (simulateQ encodedSha.typedImpl (read msg.val)).run (persistent, snapshot) = pure (word, (persistent, snapshot)) := by
  rw [protectedRead_step, randomOracle.run_eq, cached, map_pure]

/-- A public first read can precede an adaptive replacement of the ordinary
snapshot. The later physical signing call uses that first read's one
uniform digest, with the original byte message in its signing log. -/
theorem publicThenSign_protected_fresh (secret : P256Scalar) (msg : Message) (log : SigningLog)
    (persistent : DigestOracle.QueryCache) (snapshot : PublicDigestSpec.QueryCache) (fresh : persistent msg = none)
    (replace : BindingDigest → PublicDigestSpec.QueryCache → PublicDigestSpec.QueryCache) :
    (do
      let (word, caches) ← (simulateQ encodedSha.typedImpl (read msg.val)).run (persistent, snapshot)
      let reply ← (simulateQ encodedSha.typedImpl (simulateQ routeRaw
        (byteSigningProgram secret (PublicPhysical.query (.inl (.inr msg.val))) log))).run
          (caches.1, replace word caches.2)
      pure (word, reply)) = (do
      let word ← $ᵗ BindingDigest
      let signature ← Signing.randomizedSign p256XModOrder p256Generator secret (InnerDigestSigning.p256Representative word)
      pure (word, ((signature, (Signing.advanceLog (0, log) msg.val signature).2),
        (persistent.cacheQuery msg word, replace word snapshot)))) := by
  rw [protectedRead_step, randomOracle.run_eq, fresh, bind_map_left, bind_assoc]
  simp only [pure_bind]
  refine bind_congr fun word => ?_
  rw [liveSigner_protected_cached _ _ _ _ _ word (OracleSpec.QueryCache.cacheQuery_self persistent msg word), bind_assoc]
  rfl

/-- Every reply to a protected signing request, including a refusal, leaves
the selected digest available to subsequent raw public reads and signings
from any replacement ordinary cache. -/
theorem liveSigner_protected_readback (secret : P256Scalar) (msg : Message) (log : SigningLog)
    (persistent : DigestOracle.QueryCache) (snapshot : PublicDigestSpec.QueryCache)
    (out : (Option (Signing.Signature P256Scalar) × SigningLog) ×
      (DigestOracle.QueryCache × PublicDigestSpec.QueryCache))
    (hit : out ∈ support ((simulateQ encodedSha.typedImpl (simulateQ routeRaw
      (byteSigningProgram secret (PublicPhysical.query (.inl (.inr msg.val))) log))).run (persistent, snapshot))) :
    ∃ word, out.2.1 msg = some word ∧ out.2.2 = snapshot ∧
      ∀ replacement, (simulateQ encodedSha.typedImpl (read msg.val)).run (out.2.1, replacement) =
        pure (word, (out.2.1, replacement)) := by
  rw [liveSigner_protected_run, mem_support_bind_iff] at hit
  obtain ⟨⟨word, cached⟩, readHit, signHit⟩ := hit
  rw [mem_support_bind_iff] at signHit
  obtain ⟨_, _, signHit⟩ := signHit
  rw [support_pure, Set.mem_singleton_iff] at signHit
  subst out
  have held : cached msg = some word := by
    rw [randomOracle.run_eq] at readHit
    cases previous : persistent msg with
    | none =>
        rw [previous, mem_support_bind_iff] at readHit
        obtain ⟨fresh, _, found⟩ := readHit
        rw [support_pure, Set.mem_singleton_iff] at found
        rcases found with ⟨⟩
        exact OracleSpec.QueryCache.cacheQuery_self _ _ _
    | some old =>
        rw [previous, support_pure, Set.mem_singleton_iff] at readHit
        rcases readHit with ⟨⟩
        exact previous
  exact ⟨word, held, rfl, fun replacement => public_protected_cached msg cached replacement word held⟩

def protectedRawQuery : Raw.Domain → Prop
  | .inl _ => False
  | .inr key => Protected key

instance : DecidablePred protectedRawQuery := fun query => by
  cases query <;> unfold protectedRawQuery <;> infer_instance

/-- Any adaptive replay whose SHA reads are confined to the complement
leaves the persistent signing-message cache unchanged. This applies to
initially unfilled cells as well as messages read by prior branches. -/
theorem publicComplement_preserves {A : Type} (P : OracleComp Raw A)
    (avoids : IsQueryBoundP P protectedRawQuery 0) (persistent : DigestOracle.QueryCache)
    (snapshot : PublicDigestSpec.QueryCache)
    (out : A × (DigestOracle.QueryCache × PublicDigestSpec.QueryCache))
    (hit : out ∈ support ((simulateQ encodedSha.typedImpl (simulateQ routeRaw P)).run (persistent, snapshot))) :
    out.2.1 = persistent := by
  induction P using OracleComp.inductionOn generalizing persistent snapshot out with
  | pure _ =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hit
      subst out
      rfl
  | query_bind t next ih =>
      rw [isQueryBoundP_query_bind_iff] at avoids
      have noQuery := avoids.1.resolve_right (Nat.lt_irrefl 0)
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hit
      cases t with
      | inl n =>
          have coin : routeRaw (.inl n) = liftComp (unifSpec.query n : ProbComp (Fin (n + 1))) World := rfl
          rw [coin, typed_coins, bind_map_left, mem_support_bind_iff] at hit
          obtain ⟨reply, _, remaining⟩ := hit
          exact ih reply (by simpa only [protectedRawQuery, ite_false] using avoids.2 reply)
            persistent snapshot out remaining
      | inr key =>
          have outside : ¬ Protected key := noQuery
          rw [routeRaw, unprotectedRead_step outside, bind_map_left, mem_support_bind_iff] at hit
          obtain ⟨⟨word, ordinary⟩, _, remaining⟩ := hit
          exact ih word (by simpa only [Nat.zero_sub, ite_self] using avoids.2 word)
            persistent ordinary out remaining

def protectedCache (table : Cache) : DigestOracle.QueryCache := ⟨fun msg => table msg.val⟩

/-- Writing an unprotected byte address preserves the protected cache,
including addresses that have not yet been queried. -/
theorem program_preserves {table updated : Cache} {key : ByteArray} {word : BindingDigest}
    (outside : ¬ Protected key) (write : program table key word = some updated) :
    protectedCache updated = protectedCache table := by
  unfold program at write
  cases old : table key with
  | none =>
      simp only [old, Option.some.injEq] at write
      subst updated
      apply OracleSpec.QueryCache.ext
      intro msg
      have separate : msg.val ≠ key := fun eq => outside (eq ▸ msg.property)
      exact Function.update_of_ne separate _ _
  | some digest =>
      by_cases agrees : digest = word
      · simp only [old, agrees, ite_true, Option.some.injEq] at write
        subst updated
        rfl
      · simp [old, agrees] at write

theorem programChallenge_preserves {limbs reps : Nat} {table updated : Cache} {key : ByteArray}
    {word : BindingDigest} (changes : ForkChallengeAddress limbs reps key)
    (write : program table key word = some updated) : protectedCache updated = protectedCache table :=
  program_preserves (challenge_outside changes) write

/-- The b0 write and both digest-seeded XMD block writes all miss the
protected domain, regardless of the selected target and private tape. -/
theorem programExpansion_preserves {table updated : Cache} {msg dst : ByteArray} {b0 b1 b2 : BindingDigest}
    (known : dst ∈ publicXmdTags) (write : programExpansion table msg dst b0 b1 b2 = some updated) :
    protectedCache updated = protectedCache table := by
  unfold programExpansion at write
  cases h0 : program table (b0Key msg dst) b0 with
  | none => simp [h0] at write
  | some after0 =>
      cases h1 : program after0 (blockKey b0.val 1 dst) b1 with
      | none => simp [h0, h1] at write
      | some after1 =>
          have h2 : program after1 (blockKey (b0.val ^^^ b1.val) 2 dst) b2 = some updated := by
            simpa [h0, h1] using write
          rw [program_preserves (seededBlock_outside _ _ _ known) h2,
            program_preserves (seededBlock_outside _ _ _ known) h1, program_preserves (b0_outside _ _) h0]

theorem programWith_preserves (table : Cache) (msg dst : ByteArray) (tape : ExpansionTape)
    (known : dst ∈ publicXmdTags) : protectedCache (programmedWith table msg dst tape).2 = protectedCache table := by
  unfold programmedWith
  split
  · next updated hp => exact programExpansion_preserves known hp
  · rfl

theorem programTarget_preserves {table : Cache} {msg dst : ByteArray} {target : Word48}
    {result : ExpansionResult} (known : dst ∈ publicXmdTags)
    (hit : result ∈ support (programTarget table msg dst target)) :
    protectedCache result.2 = protectedCache table := by
  rw [programTarget, support_map] at hit
  obtain ⟨_, _, rfl⟩ := hit
  exact programWith_preserves _ _ _ _ known

/-- Read the persistent cache on its protected domain, and the branch's
snapshot everywhere else. A fork can discard or replace its ordinary
snapshot while retaining the same protected cache. -/
def overlay (persistent : DigestOracle.QueryCache) (snapshot : Cache) : Cache := fun key =>
  match route key with
  | some msg => persistent msg
  | none => snapshot key

@[simp] theorem overlay_protected (persistent : DigestOracle.QueryCache) (snapshot : Cache) (msg : Message) :
    overlay persistent snapshot msg.val = persistent msg := by
  simp [overlay]

theorem overlay_outside (persistent : DigestOracle.QueryCache) (snapshot : Cache) {key : ByteArray}
    (outside : ¬ Protected key) : overlay persistent snapshot key = snapshot key := by
  simp [overlay, route_eq_none outside]

@[simp] theorem protectedCache_overlay (persistent : DigestOracle.QueryCache) (snapshot : Cache) :
    protectedCache (overlay persistent snapshot) = persistent := by
  apply OracleSpec.QueryCache.ext
  exact overlay_protected persistent snapshot

@[simp] theorem overlay_of_self (table : Cache) : overlay (protectedCache table) table = table := by
  funext key
  cases routed : route key with
  | none => simp [overlay, routed]
  | some msg =>
      simp only [overlay, routed, protectedCache]
      exact congrArg table (route_eq_some routed)

theorem overlay_write (persistent : DigestOracle.QueryCache) (snapshot : Cache) {key : ByteArray}
    (outside : ¬ Protected key) (word : BindingDigest) :
    overlay persistent (Function.update snapshot key (some word)) =
      Function.update (overlay persistent snapshot) key (some word) := by
  funext address
  by_cases same : address = key
  · subst address
    rw [overlay_outside _ _ outside, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne same]
    unfold overlay
    split
    · rfl
    · exact Function.update_of_ne same _ _

/-- A rewind can overwrite a selected registered challenge after the cut,
whether or not its branch snapshot already held a word at the selected
address. The persistent digest projection remains identical. -/
theorem overwriteChallenge_preserves {limbs reps : Nat} (table : Cache) {key : ByteArray}
    (changes : ForkChallengeAddress limbs reps key) (replacement : BindingDigest) :
    protectedCache (Function.update table key (some replacement)) = protectedCache table := by
  apply OracleSpec.QueryCache.ext
  intro msg
  have different : msg.val ≠ key := fun eq => challenge_outside changes (eq ▸ msg.property)
  exact Function.update_of_ne different _ _

theorem program_overlay (persistent : DigestOracle.QueryCache) (snapshot : Cache) {key : ByteArray}
    (outside : ¬ Protected key) (word : BindingDigest) :
    program (overlay persistent snapshot) key word = (program snapshot key word).map (overlay persistent) := by
  unfold program
  rw [overlay_outside _ _ outside]
  cases old : snapshot key with
  | none => simp only [Option.map_some, overlay_write _ _ outside]
  | some previous => by_cases same : previous = word <;> simp [same]

private theorem bindSome {A B : Type} (value : A) (resume : A → Option B) :
    (some value >>= resume) = resume value := rfl

theorem programExpansion_overlay (persistent : DigestOracle.QueryCache) (snapshot : Cache) (msg dst : ByteArray)
    (known : dst ∈ publicXmdTags) (b0 b1 b2 : BindingDigest) :
    programExpansion (overlay persistent snapshot) msg dst b0 b1 b2 =
      (programExpansion snapshot msg dst b0 b1 b2).map (overlay persistent) := by
  unfold programExpansion
  rw [program_overlay _ _ (b0_outside _ _)]
  cases h0 : program snapshot (b0Key msg dst) b0 with
  | none => rfl
  | some after0 =>
      simp only [Option.map_some, bindSome]
      rw [program_overlay persistent after0 (seededBlock_outside b0.val 1 dst known)]
      cases h1 : program after0 (blockKey b0.val 1 dst) b1 with
      | none => rfl
      | some after1 =>
          simp only [Option.map_some, bindSome]
          exact program_overlay persistent after1 (seededBlock_outside (b0.val ^^^ b1.val) 2 dst known) b2

private theorem programmedWith_overlay (persistent : DigestOracle.QueryCache) (snapshot : Cache) (msg dst : ByteArray)
    (known : dst ∈ publicXmdTags) (tape : ExpansionTape) :
    programmedWith (overlay persistent snapshot) msg dst tape =
      let out := programmedWith snapshot msg dst tape
      (out.1, overlay persistent out.2) := by
  unfold programmedWith
  rw [programExpansion_overlay _ _ _ _ known]
  cases programExpansion snapshot msg dst tape.1 tape.2.1 tape.2.2 <;> rfl

/-- Programming a registered XMD word acts on the branch cache alone. The
same protected cache is overlaid on either successful or refused output. -/
theorem programTarget_overlay (persistent : DigestOracle.QueryCache) (snapshot : Cache) (msg dst : ByteArray)
    (known : dst ∈ publicXmdTags) (target : Word48) :
    programTarget (overlay persistent snapshot) msg dst target =
      (fun z => (z.1, overlay persistent z.2)) <$> programTarget snapshot msg dst target := by
  simp only [programTarget, Functor.map_map]
  congr 1
  funext tape
  exact programmedWith_overlay _ _ _ _ known _

/-- At an unrestricted queried byte address outside the protected region,
agreement with an immutable signer is exactly agreement of that branch's
ordinary digest cell with the immutable answer. -/
theorem unrestrictedSigner_outside_iff (persistent : DigestOracle.QueryCache) (snapshot : Cache)
    (physical : ByteArray → BindingDigest) {key : ByteArray} (outside : ¬ Protected key) :
    overlay persistent snapshot key = some (physical key) ↔ snapshot key = some (physical key) := by
  rw [overlay_outside _ _ outside]

/-- Fixed physical-byte signing on any designated set of requested messages
requires branch agreement at all its unprotected addresses. The protected
part can be obtained from the persistent signer cache. -/
theorem unrestrictedSigner_held (persistent : DigestOracle.QueryCache) (snapshot : Cache)
    (physical : ByteArray → BindingDigest) (requested : ByteArray → Prop)
    (protect : ∀ msg : Message, requested msg.val → persistent msg = some (physical msg.val))
    (outsideAgreement : ∀ key, requested key → ¬ Protected key → snapshot key = some (physical key)) :
    ∀ key, requested key → overlay persistent snapshot key = some (physical key) := by
  intro key needed
  by_cases belongs : Protected key
  · exact (overlay_protected persistent snapshot ⟨key, belongs⟩).trans (protect ⟨key, belongs⟩ needed)
  · exact (unrestrictedSigner_outside_iff persistent snapshot physical belongs).mpr (outsideAgreement key needed belongs)

end DeviceBinding.SharedShaReplay.ProtectedMessages
