-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerCoupling
import DeviceBinding.AnonymousProducerOriginal
import DeviceBinding.AnonymousRegisteredPrefixScanCost
import DeviceBinding.AnonymousReplayWordPoolLaw

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {honest : Nat} {A B : Type}

/-- Translate public SHA addresses while retaining the local SHAKE addresses and private coins. -/
def labelMixedPort (label : ByteArray → ByteArray) :
    QueryImpl MixedPublicReads (OracleComp MixedPublicReads)
  | .inl (.inl n) => MixedPublicReads.query (.inl (.inl n))
  | .inl (.inr msg) => MixedPublicReads.query (.inl (.inr (label msg)))
  | .inr msg => MixedPublicReads.query (.inr msg)

private theorem translateCoins (label : ByteArray → ByteArray) (P : ProbComp A) :
    simulateQ (translatePort (honest := honest) label) (liftComp P (Ports honest)) =
      liftComp P (Ports honest) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [liftComp_bind]
    change simulateQ _ (((Ports honest).query (.inl (.inl q)) : OracleComp (Ports honest) _) >>= _) =
      ((Ports honest).query (.inl (.inl q)) : OracleComp (Ports honest) _) >>= _
    rw [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun a => ih a

private theorem translateLocalMixed (label : ByteArray → ByteArray)
    (P : OracleComp MixedPublicReads A) (shake : LocalShakeCache) :
    simulateQ (translatePort (honest := honest) label)
      (localRun (simulateQ mixedWalletPort P) shake) =
      localRun (simulateQ mixedWalletPort (simulateQ (labelMixedPort label) P)) shake := by
  induction P using OracleComp.inductionOn generalizing shake with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, localRun, StateT.run_bind] at ih ⊢
    rcases q with (n | msg) | msg
    · simp only [mixedWalletPort, simulateQ_spec_query, localStep, StateT.run_lift, labelMixedPort,
        simulateQ_bind, translatePort, simulateQ_pure, bind_assoc, pure_bind]
      exact bind_congr fun a => ih a shake
    · simp only [mixedWalletPort, simulateQ_spec_query, localStep, StateT.run_lift, labelMixedPort,
        simulateQ_bind, translatePort, simulateQ_pure, bind_assoc, pure_bind]
      exact bind_congr fun a => ih a shake
    · simp only [mixedWalletPort, simulateQ_spec_query, localStep, labelMixedPort]
      cases cell : shake msg with
      | some w =>
        simp only [StateT.run, cell, pure_bind]
        exact ih w shake
      | none =>
        simp only [StateT.run, cell, simulateQ_bind, translateCoins, bind_assoc, pure_bind]
        exact bind_congr fun w => ih w (Function.update shake msg (some w))

/-- The closing law for a prefixed client. All final histories are retained. -/
theorem translatedMixed_live (label : ByteArray → ByteArray) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp MixedPublicReads A) (logs : Logs honest) (sha : Cache) (shake : LocalShakeCache) :
    (fun z => (((z.1.1.1,z.1.2),z.2),z.1.1.2)) <$>
      runPublic (run keys (simulateQ (translatePort label)
        (localRun (simulateQ mixedWalletPort P) shake)) logs) sha =
    (fun z => (((z.1.1,logs),z.1.2),z.2)) <$> evalMixed (simulateQ (labelMixedPort label) P) sha shake := by
  rw [translateLocalMixed, ← localRun_coupling, walletMixed, evalMixed_map]

/-- Every public SHA change is accounted for by a read at its Base address.
Trial and pool namespaces are outside the Base image. -/
structure PrefixCacheAgrees (reads : List PrefixHashRead) (sha : Cache) (shake : LocalShakeCache) : Prop where
  base : ∀ msg, sha (replayAddress 0 msg) = PrefixHashRead.shaAt msg reads
  outside : ∀ k, (¬ ∃ msg, replayAddress 0 msg = k) → sha k = none
  shake : ∀ msg, shake msg = PrefixHashRead.shakeAt msg reads

theorem PrefixCacheAgrees.empty : PrefixCacheAgrees [] (fun _ => none) (fun _ => none) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem PrefixCacheAgrees.trial {reads : List PrefixHashRead} {sha : Cache} {shake : LocalShakeCache}
    (ok : PrefixCacheAgrees reads sha shake) (trial : Nat) (msg : ByteArray) :
    sha (replayAddress (trial+1) msg) = none := by
  apply ok.outside
  rintro ⟨k,eq⟩
  have tag := ((replayAddress_eq_iff 0 (trial+1) k msg).1 eq).1
  omega

theorem PrefixCacheAgrees.pool {reads : List PrefixHashRead} {sha : Cache} {shake : LocalShakeCache}
    {reps T U V : Nat} (ok : PrefixCacheAgrees reads sha shake) (i : PoolIndex reps T U V) :
    sha (poolByte i) = none := by
  apply ok.outside
  rintro ⟨k,eq⟩
  have different : (Sum.inl k : ByteArray ⊕ PoolIndex reps T U V) = .inr i :=
    (basePoolEmbedding reps T U V).injective eq
  cases different

private theorem agreesSHA {reads : List PrefixHashRead} {sha : Cache} {shake : LocalShakeCache}
    (ok : PrefixCacheAgrees reads sha shake) (msg : ByteArray) (w : BindingDigest) :
    PrefixCacheAgrees (.sha msg w :: reads)
      (Function.update sha (replayAddress 0 msg) (some w)) shake := by
  refine ⟨?_,?_,ok.shake⟩
  · intro j
    by_cases same : j = msg
    · subst j
      simp [PrefixHashRead.shaAt]
    · have diff : replayAddress 0 j ≠ replayAddress 0 msg := by
        intro eq
        exact same ((replayAddress_eq_iff 0 0 j msg).1 eq).2
      simpa only [Function.update_of_ne diff, PrefixHashRead.shaAt, ite_eq_right same] using ok.base j
  · intro k outside
    have diff : k ≠ replayAddress 0 msg := fun eq => outside ⟨msg,eq.symm⟩
    simpa only [Function.update_of_ne diff] using ok.outside k outside

private theorem agreesSHAKE {reads : List PrefixHashRead} {sha : Cache} {shake : LocalShakeCache}
    (ok : PrefixCacheAgrees reads sha shake) (msg : ByteArray) (w : Prefix128) :
    PrefixCacheAgrees (.shake msg w :: reads) sha (Function.update shake msg (some w)) := by
  refine ⟨ok.base,ok.outside,?_⟩
  intro j
  by_cases same : j = msg
  · subst j
    simp [PrefixHashRead.shakeAt]
  · simpa only [Function.update_of_ne same, PrefixHashRead.shakeAt, ite_eq_right same] using ok.shake j

private theorem updateHit {K W : Type} [DecidableEq K] (cache : K → Option W) (key : K) (word : W)
    (hit : cache key = some word) : Function.update cache key (some word) = cache := by
  rw [← hit, Function.update_eq_self]

private theorem evalMixed_coins (P : ProbComp A) (sha : Cache) (shake : LocalShakeCache) :
    evalMixed (liftComp P MixedPublicReads) sha shake = (fun a => ((a,sha),shake)) <$> P := by
  have liftRaw : Signing.ReplayAuxiliary.embed (Aux := ShakePort) (liftComp P Raw) =
      liftComp P MixedPublicReads := by
    induction P using OracleComp.inductionOn with
    | pure _ => rfl
    | query_bind q cont ih =>
      simp only [liftComp_bind]
      change Signing.ReplayAuxiliary.embed (Aux := ShakePort) ((Raw.query (.inl q) : OracleComp Raw _) >>= _) =
        (MixedPublicReads.query (.inl (.inl q)) : OracleComp MixedPublicReads _) >>= _
      simp only [Signing.ReplayAuxiliary.embed, simulateQ_bind, simulateQ_spec_query] at ih ⊢
      exact bind_congr fun a => ih a
  rw [← liftRaw, evalMixed_raw, rawRun_coins, Functor.map_map]

private theorem labeledCoins (label : ByteArray → ByteArray) (P : ProbComp A) :
    simulateQ (labelMixedPort label) (liftComp P MixedPublicReads) = liftComp P MixedPublicReads := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [liftComp_bind]
    change simulateQ _ ((MixedPublicReads.query (.inl (.inl q)) : OracleComp MixedPublicReads _) >>= _) =
      (MixedPublicReads.query (.inl (.inl q)) : OracleComp MixedPublicReads _) >>= _
    rw [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun a => ih a

private theorem evalMixed_sha (key : ByteArray) (sha : Cache) (shake : LocalShakeCache) :
    evalMixed (MixedPublicReads.query (.inl (.inr key))) sha shake =
      (fun z => (z,shake)) <$>
        (Signing.Table.impl (fun _ => $ᵗ BindingDigest) (.inr key)).run sha := by
  change evalMixed (Signing.ReplayAuxiliary.embed (Aux := ShakePort) (Raw.query (.inr key))) sha shake = _
  rw [evalMixed_raw]
  simp only [runPublic, simulateQ_spec_query]

/-- Every reached mixed read reconciles the captured pre-nonce reads with
the actual lazy stores. Cache hits record the cached answer. Cache misses
store the newly drawn answer at the same physical cell. -/
theorem recordedPrefix_live_agrees (P : OracleComp MixedPublicReads A)
    (log : List PrefixHashRead) (sha : Cache) (shake : LocalShakeCache)
    (prior : PrefixCacheAgrees log sha shake)
    {out : ((A × List PrefixHashRead) × Cache) × LocalShakeCache}
    (seen : out ∈ support (evalMixed
      (simulateQ (labelMixedPort (replayAddress 0)) (recordPrefixFrom P log)) sha shake)) :
    PrefixCacheAgrees out.1.1.2 out.1.2 out.2 := by
  induction P using OracleComp.inductionOn generalizing log sha shake with
  | pure a =>
    simp only [recordPrefixFrom, simulateQ_pure, StateT.run_pure, evalMixed, support_pure,
      Set.mem_singleton_iff] at seen
    subst out
    exact prior
  | query_bind q cont ih =>
    rw [recordPrefixFrom_query, simulateQ_bind, simulateQ_spec_query, evalMixed_bind, mem_support_bind_iff] at seen
    obtain ⟨step,read,again⟩ := seen
    apply ih step.1.1 _ _ _ _ again
    rcases q with (n | msg) | msg
    · change step ∈ support (evalMixed (liftComp (unifSpec.query n : ProbComp (unifSpec.Range n)) MixedPublicReads) sha shake) at read
      rw [evalMixed_coins, support_map] at read
      obtain ⟨_,_,rfl⟩ := read
      exact prior
    · simp only [labelMixedPort, evalMixed_sha, Signing.Table.impl, StateT.run] at read
      cases cell : sha (replayAddress 0 msg) with
      | some word =>
        simp only [cell,map_pure,support_pure,Set.mem_singleton_iff] at read
        subst step
        simpa only [recordPrefixRead,updateHit _ _ _ cell] using agreesSHA prior msg word
      | none =>
        simp only [cell,Functor.map_map,support_map] at read
        obtain ⟨word,_,rfl⟩ := read
        exact agreesSHA prior msg word
    · simp only [labelMixedPort, evalMixed_shake, Signing.Table.impl, StateT.run] at read
      cases cell : shake msg with
      | some word =>
        simp only [cell,map_pure,support_pure,Set.mem_singleton_iff] at read
        subst step
        simpa only [recordPrefixRead,updateHit _ _ _ cell] using agreesSHAKE prior msg word
      | none =>
        simp only [cell,Functor.map_map,support_map] at read
        obtain ⟨word,_,rfl⟩ := read
        exact agreesSHAKE prior msg word

end DeviceBinding.AnonymousEnrollment.MultiUser

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket
open SharedShaReplay.AuxiliaryCommon

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {honest controlled L width limbs : Nat} {G1 State Nonce : Type} [SampleableType Nonce]
variable (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)

local notation "Setup" => SetupContext schema I.PK G1 Nonce State honest controlled
local notation "Captured" => Option (PublicPrefix schema I.PK G1 State honest controlled × Nonce) × List PrefixHashRead

/-- The nonce is sampled only after successful registration and issuance.
The additional log keeps the actual prefix reads on the aborted branch as well. -/
noncomputable def registeredSetupRecorded (pub : Fin honest → PublicKey) : OracleComp MixedPublicReads Captured := do
  let (prepared,reads) ← recordPrefix (publicPrefix I schema choose pre pub)
  match prepared with
  | none => pure (none,reads)
  | some p =>
    let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
    pure (some (p,nonce),reads)

def recordedSetupContext (result : Captured) : Setup :=
  result.1.map (fun p => (p.1,p.2,result.2))

private theorem registeredSetup_forgetRecorded (pub : Fin honest → PublicKey) :
    registeredSetup I schema choose pre (Nonce := Nonce) pub =
      recordedSetupContext I schema <$> simulateQ (mixedWalletPort (honest := honest))
        (registeredSetupRecorded I schema choose pre pub) := by
  simp only [registeredSetup, registeredSetupRecorded, simulateQ_bind, map_bind]
  apply bind_congr
  rintro ⟨_ | p, reads⟩
  · rfl
  · simp only [simulateQ_pure, simulateQ_bind, map_bind, map_pure]
    rfl

/-- The actual native registered setup, with the read log available in both result branches. -/
noncomputable def registeredPrefixPortsRecorded (pub : Fin honest → PublicKey) :
    OracleComp (Ports honest) (Captured × LocalShakeCache) :=
  simulateQ (translatePort (replayAddress 0))
    (localRun (simulateQ mixedWalletPort (registeredSetupRecorded I schema choose pre pub)) (fun _ => none))

/-- The native registered setup is exactly the projection of the decorated
one, including the SHA calls made before registration aborts. -/
theorem registeredPrefixPorts_recorded_eq (pub : Fin honest → PublicKey) :
    registeredPrefixPorts I schema choose pre (Nonce := Nonce) pub =
      (fun z => (recordedSetupContext I schema z.1,z.2)) <$>
        registeredPrefixPortsRecorded I schema choose pre pub := by
  simp only [registeredPrefixPorts, registeredSetup_forgetRecorded, localRun, simulateQ_map,
    StateT.run_map, registeredPrefixPortsRecorded]

private theorem registeredSetupRecorded_agrees (pub : Fin honest → PublicKey)
    {out : (Captured × SharedShaXmd.Cache) × LocalShakeCache}
    (seen : out ∈ support (evalMixed
      (simulateQ (labelMixedPort (replayAddress 0)) (registeredSetupRecorded I schema choose pre pub))
      (fun _ => none) (fun _ => none))) :
    PrefixCacheAgrees out.1.1.2 out.1.2 out.2 := by
  simp only [registeredSetupRecorded, simulateQ_bind, evalMixed_bind, mem_support_bind_iff] at seen
  obtain ⟨⟨⟨⟨prepared,reads⟩,sha⟩,shake⟩, supported, done⟩ := seen
  have reached := recordedPrefix_live_agrees (publicPrefix I schema choose pre pub) []
    (fun _ => none) (fun _ => none) PrefixCacheAgrees.empty supported
  cases prepared with
  | none =>
    simp only [simulateQ_pure, evalMixed, StateT.run_pure, support_pure, Set.mem_singleton_iff] at done
    subst out
    exact reached
  | some p =>
    rw [simulateQ_bind, evalMixed_bind, mem_support_bind_iff] at done
    obtain ⟨z,draw,done⟩ := done
    rw [labeledCoins,evalMixed_coins,support_map] at draw
    obtain ⟨nonce,_,rfl⟩ := draw
    simp only [simulateQ_pure, evalMixed, StateT.run_pure, support_pure, Set.mem_singleton_iff] at done
    subst out
    exact reached

/-- At every reached result of the physical setup, the two public caches
agree with the captured reads and the signer logs are preserved. -/
theorem registeredPrefixPortsRecorded_live (pub : Fin honest → PublicKey) (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    {out : ((Captured × LocalShakeCache) × Logs honest) × SharedShaXmd.Cache}
    (seen : out ∈ support (runPublic
      (run keys (registeredPrefixPortsRecorded I schema choose pre pub) logs) (fun _ => none))) :
    PrefixCacheAgrees out.1.1.1.2 out.2 out.1.1.2 ∧ out.1.2 = logs := by
  let z := (((out.1.1.1,out.1.2),out.2),out.1.1.2)
  have joined : z ∈ support ((fun v => (((v.1.1.1,v.1.2),v.2),v.1.1.2)) <$>
      runPublic (run keys (registeredPrefixPortsRecorded I schema choose pre pub) logs) (fun _ => none)) := by
    rw [support_map]
    exact ⟨out,seen,rfl⟩
  rw [registeredPrefixPortsRecorded, translatedMixed_live,support_map] at joined
  obtain ⟨v,hv,same⟩ := joined
  have agreed := registeredSetupRecorded_agrees I schema choose pre pub hv
  have obs : (((v.1.1,v.2),logs),v.1.2) = out :=
    congrArg (fun w : (((Captured × Logs honest) × SharedShaXmd.Cache) × LocalShakeCache) =>
      (((w.1.1.1,w.2),w.1.1.2),w.1.2)) same
  subst out
  exact ⟨agreed,rfl⟩

/-- The conditional replay receives precisely the logged Base and SHAKE
cells on a successful setup, and all trial and pool addresses are fresh.
On a registration abort, the existential log still accounts for every read. -/
theorem registeredPrefixPorts_live (pub : Fin honest → PublicKey) (keys : Fin honest → EnrollmentSecret)
    (logs : Logs honest) {out : ((Setup × LocalShakeCache) × Logs honest) × SharedShaXmd.Cache}
    (seen : out ∈ support (runPublic
      (run keys (registeredPrefixPorts I schema choose pre pub) logs) (fun _ => none))) :
    ∃ reads, PrefixCacheAgrees reads out.2 out.1.1.2 ∧ out.1.2 = logs ∧
      ∀ p nonce saved, out.1.1.1 = some (p,nonce,saved) → saved = reads := by
  rw [registeredPrefixPorts_recorded_eq] at seen
  simp only [run, simulateQ_map, StateT.run_map, rawRun_map, support_map] at seen
  obtain ⟨v,hv,rfl⟩ := seen
  have live := registeredPrefixPortsRecorded_live I schema choose pre pub keys logs hv
  refine ⟨v.1.1.1.2,live.1,live.2,?_⟩
  intro p nonce saved eq
  cases h : v.1.1.1.1 with
  | none => simp [recordedSetupContext,h] at eq
  | some x =>
    simpa [recordedSetupContext,h] using (congrArg (Option.map (fun t => t.2.2)) eq).symm

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
