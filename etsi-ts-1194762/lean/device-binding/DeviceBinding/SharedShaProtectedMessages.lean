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

end DeviceBinding.SharedShaReplay.ProtectedMessages
