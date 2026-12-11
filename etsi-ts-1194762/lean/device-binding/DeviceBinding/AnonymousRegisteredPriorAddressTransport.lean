-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredPriorAddressBounds
import DeviceBinding.AnonymousDigestBase

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open Signing.ReplayAuxiliary
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

variable {honest limbs N L : Nat}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)

/-- The first physical pass reads the pulled-back base SHA table and the
same saved SHAKE state as the ordinary mixed wallet. The score sees the
actual first pass's returned value. -/
theorem nativeFirstResult_fromCache {A : Type} (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) A) (shake : LocalShakeCache) (logs : Logs honest) (initial : Cache) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      ((fun z => z.1.1.1.1) <$> MultiUser.run keys
        (compiled (walletPass (replayAddress 0) P Rewinding.fixedTape.empty shake) (fun _ => none)) logs) initial =ᵈ
      (fun z => z.1.1.1) <$> evalMixed (runWallet keys P logs) (fun k => initial (replayAddress 0 k)) shake := by
  let tag : ByteArray ↪ ByteArray := ReplayTable.baseTag.trans ReplayTable.addressMap
  let actual := (fun z => z.1.1.1.1) <$> MultiUser.run keys
    (compiled (walletPass (replayAddress 0) P Rewinding.fixedTape.empty shake) (fun _ => none)) logs
  let extended := (fun z => z.1.1.1) <$> MultiUser.run keys
    (compiled (afterWallet (replayAddress 0) P shake (fun _ => pure ())) (fun _ => none)) logs
  have extension : afterWallet (replayAddress 0) P shake (fun _ => (pure () : OracleComp (Requests honest) Unit)) =
      (fun z => (z.1.1,())) <$> walletPass (replayAddress 0) P Rewinding.fixedTape.empty shake := by
    unfold afterWallet
    simp [map_eq_bind_pure_comp]
  have same : actual = extended := by
    simp only [actual, extended, extension, compiled, MultiUser.run, simulateQ_map, StateT.run_map,
      Functor.map_map]
  change Signing.Table.run (fun _ => $ᵗ BindingDigest) actual initial =ᵈ _
  rw [same]
  refine (afterWallet_original_lazy (replayAddress 0) keys P shake logs initial _).trans ?_
  have route := (native_route_fromCache tag keys (localRun P shake) logs logs initial).map Prod.fst
  have framed : (tag : ByteArray → ByteArray) = replayAddress 0 := rfl
  have restrict : ReplayTable.pullback tag initial = (fun k => initial (replayAddress 0 k)) := rfl
  rw [restrict] at route
  rw [localRun_coupling]
  simpa only [Signing.Table.run,runPublic,simulateQ_map,StateT.run_map,Functor.map_map,framed] using route

private def roleSeedAddress (root : BindingDigest) (role : Option SMRound) : ByteArray :=
  b0Key (roleInput role root) (roleDST role)

private def pinRoleLog (table : ByteArray → BindingDigest) (root : BindingDigest)
    (roles : List (Option SMRound)) : List PrefixHashRead :=
  roles.map fun role => .sha (roleSeedAddress root role) (table (roleSeedAddress root role))

private def readRoleLog {M : Type → Type} [Monad M] (read : ByteArray → M BindingDigest)
    (root : BindingDigest) : List (Option SMRound) → M (List PrefixHashRead)
  | [] => pure []
  | role :: rest => do
    let seed ← read (roleSeedAddress root role)
    let later ← readRoleLog read root rest
    pure (PrefixHashRead.sha (roleSeedAddress root role) seed :: later)

private noncomputable def priorPinScore (p : Profile) (limbs reps : Nat)
    (before : List PrefixHashRead) (c : Center) (seeds : List PrefixHashRead) : Bool :=
  decide (AnyRegisteredPrefixPin limbs reps (fieldRounds p) c.binding c.bbsSeed before seeds)

noncomputable def fixedPriorScore (p : Profile) (limbs reps : Nat)
    (before : List PrefixHashRead) (table : ByteArray → BindingDigest) (c : Option Center) : Bool :=
  (c.map fun x => priorPinScore p limbs reps before x (pinRoleLog table x.binding (fieldRounds p))).getD false

private theorem pinRoleLog_exact (table : ByteArray → BindingDigest) (root : BindingDigest)
    (roles : List (Option SMRound)) (role : Option SMRound) (mem : role ∈ roles) :
    PrefixHashRead.shaAt (roleSeedAddress root role) (pinRoleLog table root roles) =
      some (table (roleSeedAddress root role)) := by
  induction roles with
  | nil => simp at mem
  | cons first rest ih =>
    by_cases same : roleSeedAddress root role = roleSeedAddress root first
    · simp [pinRoleLog, PrefixHashRead.shaAt, same]
    · have h : role ∈ rest := (List.mem_cons.mp mem).resolve_left (fun eq => same (congrArg (roleSeedAddress root) eq))
      simpa only [pinRoleLog, List.map_cons, PrefixHashRead.shaAt, ite_eq_right same] using ih h

/-- A prior-address exception in an accepted original's center fires
the score at the same fixed SHA table. -/
theorem nativePriorPin_fixed_detected (p : Profile) (before : List PrefixHashRead)
    (table : ByteArray → BindingDigest) (c : Center)
    (pin : RegisteredPriorAddressPin p limbs base.transfer.reps table before c) :
    fixedPriorScore p limbs base.transfer.reps before table (some c) = true := by
  exact decide_eq_true (registeredPriorAddressPin_to_logged p limbs base.transfer.reps table before
    (pinRoleLog table c.binding (fieldRounds p)) c (pinRoleLog_exact table c.binding _) pin)

/-- The measured oldest-row score covers the checked-center prior-address
branch in the registered picker. -/
theorem nativePriorPin_oldest_detected (p : Profile) (before : List PrefixHashRead)
    (table : ByteArray → BindingDigest) (rows : List (LayoutRow base × WalletLog honest))
    (original : LayoutRow base × WalletLog honest) (c : Center)
    (old : rows.getLast? = some original) (center : rowCenter base original = some c)
    (pin : RegisteredPriorAddressPin p limbs base.transfer.reps table before c) :
    fixedPriorScore p limbs base.transfer.reps before table (rows.getLast?.bind (fun row => row.1.forkCenter)) = true := by
  have observed : original.1.forkCenter = some c := by
    cases accepted : original.1.original.accepted with
    | none => simp [rowCenter, accepted] at center
    | some _ => simpa [rowCenter, accepted] using center
  simpa only [old, Option.bind_some, observed] using nativePriorPin_fixed_detected base p before table c pin

private theorem readRoleLog_fixed (sha : ByteArray → BindingDigest) (root : BindingDigest)
    (roles : List (Option SMRound)) :
    simulateQ (Signing.Table.fixed sha) (readRoleLog (fun k => raw (replayAddress 0 k)) root roles) =
      pure (pinRoleLog (sha ∘ replayAddress 0) root roles) := by
  induction roles with
  | nil => rfl
  | cons role rest ih =>
    have one (k : ByteArray) : simulateQ (Signing.Table.fixed sha) (raw (replayAddress 0 k)) =
        pure (sha (replayAddress 0 k)) := rfl
    simp only [readRoleLog, simulateQ_bind, one, pure_bind, ih, simulateQ_pure, pinRoleLog,
      List.map_cons, Function.comp_apply]

variable {base}

private def walletRead (key : ByteArray) : OracleComp (WalletClient honest) BindingDigest :=
  (WalletClient honest).query (.inr (.inl (.inl key)))

private theorem walletReadRoleLog_fixed (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (tab : Key honest → Reply) (log : Signing.PassLog P256Scalar (SignRequest honest)) (root : BindingDigest)
    (roles : List (Option SMRound)) :
    (simulateQ (walletFixed table shake tab)
      (readRoleLog walletRead root roles)).run log = pure (pinRoleLog table root roles,log) := by
  induction roles with
  | nil => rfl
  | cons role rest ih =>
    have one (key : ByteArray) : (simulateQ (walletFixed table shake tab) (walletRead key)).run log =
        pure (table key,log) := rfl
    simp only [readRoleLog, simulateQ_bind, StateT.run_bind, one, pure_bind, ih, simulateQ_pure,
      StateT.run_pure, pinRoleLog, List.map_cons]

variable (base)

/-- Score the oldest row using one ordinary base SHA read per scheduled field role. -/
noncomputable def registeredPriorPinProbe (p : Profile) (before : List PrefixHashRead)
    (rows : List (LayoutRow base × WalletLog honest)) : OracleComp Raw Bool :=
  match rows.getLast?.bind (fun row => row.1.forkCenter) with
  | none => pure false
  | some c => priorPinScore p limbs base.transfer.reps before c <$>
      readRoleLog (fun k => raw (replayAddress 0 k)) c.binding (fieldRounds p)

/-- The physical registered rows return a prior-pin report after observing
the original B0 cells through the ordinary base SHA port. -/
noncomputable def registeredRawRows_priorPin (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (pk : I.PK) (nonce : ByteArray) (client : OracleComp (WalletClient honest) ByteArray)
    (S T U V : Nat) (shake : LocalShakeCache) (logs : Logs honest) (before : List PrefixHashRead) : OracleComp Raw Bool :=
  registeredRawRows base I v parsed req full keys p pk nonce client S T U V shake logs >>=
    registeredPriorPinProbe base p before

private noncomputable def walletPriorPin (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (client : OracleComp (WalletClient honest) ByteArray) (before : List PrefixHashRead) :
    OracleComp (WalletClient honest) Bool := do
  let row ← registeredRow base I v parsed req full p pk nonce client
  match row.forkCenter with
  | none => pure false
  | some c => priorPinScore p limbs base.transfer.reps before c <$> readRoleLog walletRead c.binding (fieldRounds p)

/-- The selected pin reads agree with the base SHA table used by the registered rows. -/
theorem registeredPriorPinProbe_fixed (p : Profile) (before : List PrefixHashRead)
    (rows : List (LayoutRow base × WalletLog honest)) (sha : ByteArray → BindingDigest) :
    simulateQ (Signing.Table.fixed sha) (registeredPriorPinProbe base p before rows) =
      pure (fixedPriorScore p limbs base.transfer.reps before (sha ∘ replayAddress 0)
        (rows.getLast?.bind (fun row => row.1.forkCenter))) := by
  unfold registeredPriorPinProbe
  cases (rows.getLast?.bind (fun row => row.1.forkCenter)) with
  | none => rfl
  | some a => simp only [simulateQ_map, readRoleLog_fixed, map_pure, fixedPriorScore,
      Option.map_some, Option.getD_some]

/-- The measured physical pin score is the oldest registered row's logical
prior-address predicate on the same base table used by the row schedule. -/
theorem registeredRawRows_priorPin_fixed (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (pk : I.PK) (nonce : ByteArray) (client : OracleComp (WalletClient honest) ByteArray)
    (S T U V : Nat) (shake : LocalShakeCache) (logs : Logs honest) (before : List PrefixHashRead)
    (sha : ByteArray → BindingDigest) :
    simulateQ (Signing.Table.fixed sha)
      (registeredRawRows_priorPin base I req full v parsed keys p pk nonce client S T U V shake logs before) =
      (fun rows => fixedPriorScore p limbs base.transfer.reps before (sha ∘ replayAddress 0)
        (rows.getLast?.bind (fun row => row.1.forkCenter))) <$>
      simulateQ (Signing.Table.fixed sha) (registeredRawRows base I v parsed req full keys p pk nonce client S T U V shake logs) := by
  simp only [registeredRawRows_priorPin, simulateQ_bind, registeredPriorPinProbe_fixed, bind_pure_comp]

/-- Every prior-pin probe uses the ordinary base SHA namespace. -/
theorem registeredPriorPinProbe_addressRange (p : Profile) (before : List PrefixHashRead)
    (rows : List (LayoutRow base × WalletLog honest)) (T U V : Nat) :
    IsQueryBoundP (registeredPriorPinProbe base p before rows)
      (ReplayTable.outsideImage (basePoolEmbedding base.transfer.reps T U V)) 0 := by
  let e := basePoolEmbedding base.transfer.reps T U V
  have one (k : ByteArray) : IsQueryBoundP (raw (replayAddress 0 k)) (ReplayTable.outsideImage e) 0 :=
    (isQueryBoundP_query_iff _ _ 0).2 (fun missing => (missing ⟨.inl k,rfl⟩).elim)
  have read (root : BindingDigest) (roles : List (Option SMRound)) :
      IsQueryBoundP (readRoleLog (fun k => raw (replayAddress 0 k)) root roles) (ReplayTable.outsideImage e) 0 := by
    induction roles with
    | nil => exact isQueryBoundP_pure _ _ 0
    | cons role rest ih =>
      unfold readRoleLog
      exact isQueryBoundP_bind (m := 0) (one _) (fun _ _ =>
        isQueryBoundP_bind (m := 0) ih (fun _ _ => isQueryBoundP_pure _ _ 0))
  unfold registeredPriorPinProbe
  cases (rows.getLast?.bind (fun row => row.1.forkCenter)) with
  | none => exact isQueryBoundP_pure _ _ 0
  | some c =>
    rw [isQueryBoundP_map_iff]
    exact read c.binding (fieldRounds p)

/-- The extra pin probes query only the base namespace, so the common
physical mixture can observe them alongside the registered replay rows. -/
theorem registeredRawRows_priorPin_addressRange (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (pk : I.PK) (nonce : ByteArray) (client : OracleComp (WalletClient honest) ByteArray)
    (S T U V : Nat) (shake : LocalShakeCache) (logs : Logs honest) (before : List PrefixHashRead) :
    IsQueryBoundP (registeredRawRows_priorPin base I req full v parsed keys p pk nonce client S T U V shake logs before)
      (ReplayTable.outsideImage (basePoolEmbedding base.transfer.reps T U V)) 0 := by
  let e := basePoolEmbedding base.transfer.reps T U V
  have tracked : IsQueryBoundP
      (registeredRawRows base I v parsed req full keys p pk nonce client S T U V shake logs)
      (ReplayTable.outsideImage e) 0 := by
    apply isQueryBoundP_bind (n := 0) (m := 0)
    · rw [liftComp_eq_liftM]
      apply IsQueryBoundP.of_imp _ (isQueryBoundP_liftM_isRight _)
      rintro (_ | _) bad
      · exact False.elim bad
      · rfl
    · intro words _
      rw [isQueryBoundP_map_iff]
      exact registeredRows_addressRange base I v parsed req full keys p pk nonce client words shake logs
  exact isQueryBoundP_bind (m := 0) tracked (fun rows _ =>
    registeredPriorPinProbe_addressRange base p before rows T U V)

/-- The actual registered row schedule has the prior-pin law of the same
native first row in the two saved ordinary caches. -/
theorem registeredRawRows_priorPin_fromCache (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (pk : I.PK) (nonce : ByteArray) (client : OracleComp (WalletClient honest) ByteArray)
    (S T U V : Nat) (shake : LocalShakeCache) (logs : Logs honest) (before : List PrefixHashRead) (initial : Cache) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredRawRows_priorPin base I req full v parsed keys p pk nonce client S T U V shake logs before) initial =ᵈ
      (fun z => z.1.1.1) <$> evalMixed (runWallet keys
        (walletPriorPin base I req full v parsed p pk nonce client before) logs)
        (fun k => initial (replayAddress 0 k)) shake := by
  refine EvalDistEq.trans ?_ (nativeFirstResult_fromCache keys _ shake logs initial)
  apply rawRun_law
  intro sha
  let score := fun c => fixedPriorScore p limbs base.transfer.reps before (sha ∘ replayAddress 0) c
  rw [registeredRawRows_priorPin_fixed, simulateQ_map]
  refine (registeredRawRows_oldest_marginal base I req full v parsed keys p pk nonce client S T U V shake logs sha
    (fun row => score (row.bind (fun x => x.1.forkCenter)))).trans ?_
  let original := registeredRow base I v parsed req full p pk nonce client
  let measured := walletPriorPin base I req full v parsed p pk nonce client before
  change _ =ᵈ (fun z => z.1.1.1.1) <$> MultiUser.DigestSigning.fixedRun sha keys
    (compiled (walletPass (replayAddress 0) measured Rewinding.fixedTape.empty shake) (fun _ => none)) logs
  refine firstWalletPass_map_law sha keys (replayAddress 0) original measured
    (fun x => score x.1.forkCenter) Prod.fst shake logs ?_
  intro sh tab
  simp only [original, measured, walletPriorPin, simulateQ_bind, StateT.run_bind, map_bind]
  rw [map_eq_bind_pure_comp]
  apply EvalDistEq.of_evalDist_eq
  congr 1
  apply bind_congr
  intro z
  cases h : z.1.forkCenter with
  | none => simp [h, score, fixedPriorScore]
  | some c =>
    simp [h, simulateQ_map, StateT.run_map, walletReadRoleLog_fixed, score, fixedPriorScore]

private theorem evalMixed_label_raw (tag : ByteArray ↪ ByteArray) (q : Raw.Domain)
    (sha : Cache) (shake : LocalShakeCache) :
    (fun z => ((z.1.1, ReplayTable.pullback tag z.1.2),z.2)) <$>
      evalMixed (simulateQ (labelMixedPort tag) (MixedPublicReads.query (.inl q))) sha shake =
      evalMixed (MixedPublicReads.query (.inl q)) (ReplayTable.pullback tag sha) shake := by
  let query : OracleComp Raw (Raw.Range q) := Raw.query q
  have labeled : simulateQ (labelMixedPort tag) (MixedPublicReads.query (.inl q)) =
      embed (Aux := ShakePort) (ReplayTable.embedProgram tag query) := by
    cases q <;> rfl
  change _ = evalMixed (embed (Aux := ShakePort) query) _ _
  rw [labeled, evalMixed_raw, evalMixed_raw]
  simp only [Functor.map_map]
  cases q with
  | inl coin =>
    simp [query, runPublic, ReplayTable.embedProgram, ReplayTable.embedStep, Signing.Table.impl, StateT.run_lift]
  | inr key =>
    have cell : ReplayTable.pullback tag sha key = sha (tag key) := rfl
    cases hit : sha (tag key) <;>
      simp [query, runPublic, ReplayTable.embedProgram, ReplayTable.embedStep, Signing.Table.impl,
        StateT.run, cell, hit]
    apply congrArg (fun f => f <$> ($ᵗ BindingDigest))
    funext d
    change ((d, ReplayTable.pullback tag (Function.update sha (tag key) (some d))),shake) =
      ((d, Function.update (ReplayTable.pullback tag sha) key (some d)),shake)
    rw [ReplayTable.pullback_update]


/-- Pull back a framed physical SHA cache along the base embedding, while
preserving the actual SHAKE cache and all logical prefix results. -/
theorem evalMixed_label_pullback {A : Type} (tag : ByteArray ↪ ByteArray)
    (P : OracleComp MixedPublicReads A) (sha : Cache) (shake : LocalShakeCache) :
    (fun z => ((z.1.1, ReplayTable.pullback tag z.1.2),z.2)) <$>
      evalMixed (simulateQ (labelMixedPort tag) P) sha shake =
      evalMixed P (ReplayTable.pullback tag sha) shake := by
  induction P using OracleComp.inductionOn generalizing sha shake with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind, evalMixed_bind, map_bind]
    rcases q with q | key
    · rw [← evalMixed_label_raw tag q sha shake, bind_map_left]
      exact bind_congr fun z => ih z.1.1 z.1.2 z.2
    · have label : simulateQ (labelMixedPort tag) (MixedPublicReads.query (.inr key)) =
          MixedPublicReads.query (.inr key) := rfl
      rw [label, evalMixed_shake, evalMixed_shake, bind_map_left, bind_map_left]
      exact bind_congr fun z => ih z.1 sha z.2

private def ShaReadsAgree (sha : ByteArray → BindingDigest) (reads : List PrefixHashRead) : Prop :=
  ∀ key value, PrefixHashRead.sha key value ∈ reads → sha key = value

private theorem fixedPublic_record_sha {A : Type} (P : OracleComp MixedPublicReads A)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (before : List PrefixHashRead)
    (agrees : ShaReadsAgree sha before) (z : A × List PrefixHashRead)
    (seen : z ∈ support (fixedPublic sha shake (recordPrefixFrom P before))) :
    ShaReadsAgree sha z.2 := by
  induction P using OracleComp.inductionOn generalizing before z with
  | pure a =>
    simp [recordPrefixFrom, fixedPublic, fixedMixedShake] at seen
    subst z
    exact agrees
  | query_bind q cont ih =>
    rw [recordPrefixFrom_query, fixedPublic_bind, mem_support_bind_iff] at seen
    obtain ⟨value, read, later⟩ := seen
    apply ih value _ _ z later
    rcases q with (coin | k) | k
    · exact agrees
    · have valueEq : value = sha k := by
        change value ∈ support (pure (sha k) : ProbComp BindingDigest) at read
        simpa using read
      subst value
      intro key word found
      rcases List.mem_cons.mp found with eq | older
      · cases eq
        rfl
      · exact agrees key word older
    · intro key word found
      rcases List.mem_cons.mp found with eq | older
      · cases eq
      · exact agrees key word older

private theorem registeredAllPinPass_roleSeeds_present {A PK Nonce : Type}
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (source : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (tail : ByteArray → Option DeviceBindingTailBytes) (roles : List (Option SMRound))
    (a : A) (nonce : Nonce) (before after : List PrefixHashRead) (c : Center)
    (seen : (some (c.binding,c.bbsSeed), after) ∈ support (recordPrefixFrom
      (registeredAllPinPass base encode produce p issuerKey request source tail roles a nonce) before)) :
    ∀ role ∈ roles, ∃ d, PrefixHashRead.shaAt (roleSeedAddress c.binding role) after = some d := by
  simp only [registeredAllPinPass, recordPrefixFrom_bind, mem_support_bind_iff] at seen
  obtain ⟨⟨wire,walletLog⟩,_,⟨_ | env,fullLog⟩,_,done⟩ := seen
  · simp [recordPrefixFrom] at done
  · simp only [Option.bind_some] at done
    generalize hSelected : readRegisteredBbsEphOutput base (request p (issuerKey a) (encode nonce).val) env wire = selected at done
    rcases selected with _ | ⟨reg,out⟩
    · simp [recordPrefixFrom] at done
    · cases hTail : tail wire with
      | none => simp [hTail, recordPrefixFrom] at done
      | some parsed =>
        rw [hTail] at done
        simp only [recordPrefixFrom_bind, mem_support_bind_iff] at done
        obtain ⟨⟨⟨inner,root⟩,rootLog⟩,_,⟨⟨⟩,roleLog⟩,fields,⟨seed,seedLog⟩,bbs,done⟩ := done
        simp only [recordPrefixFrom, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq, Option.some.injEq] at done
        obtain ⟨⟨rootEq,seedEq⟩,logEq⟩ := done
        subst root
        subst seed
        subst seedLog
        intro role mem
        obtain ⟨d,known⟩ := (readAllRoleSeeds_recorded_presence _ _ _ _ fields).2 role mem
        change PrefixHashRead.shaAt (roleSeedAddress c.binding role) roleLog = some d at known
        rw [auxiliarySeedRead_recorded _ _ _ _ _ bbs]
        by_cases same : roleSeedAddress c.binding role = b0Key (bytes out.bbs.challengePayload) bbsTag
        · exact ⟨c.bbsSeed, by simp [PrefixHashRead.shaAt, same]⟩
        · exact ⟨d, by simpa only [PrefixHashRead.shaAt, ite_eq_right same] using known⟩

private theorem priorPinScore_replace_log (p : Profile) (limbs reps : Nat)
    (before after : List PrefixHashRead) (sha : ByteArray → BindingDigest) (c : Center)
    (known : ∀ role ∈ fieldRounds p,
      PrefixHashRead.shaAt (roleSeedAddress c.binding role) after = some (sha (roleSeedAddress c.binding role))) :
    priorPinScore p limbs reps before c after =
      fixedPriorScore p limbs reps before sha (some c) := by
  have eq : AnyRegisteredPrefixPin limbs reps (fieldRounds p) c.binding c.bbsSeed before after =
      AnyRegisteredPrefixPin limbs reps (fieldRounds p) c.binding c.bbsSeed before
        (pinRoleLog sha c.binding (fieldRounds p)) := by
    unfold AnyRegisteredPrefixPin DeviceRolePin
    congr 4
    ext role
    by_cases mem : role ∈ fieldRounds p
    · have value : PrefixHashRead.shaAt (b0Key (roleInput role c.binding) (roleDST role)) after =
          PrefixHashRead.shaAt (b0Key (roleInput role c.binding) (roleDST role))
            (pinRoleLog sha c.binding (fieldRounds p)) :=
        (known role mem).trans (pinRoleLog_exact sha c.binding _ role mem).symm
      simp only [mem, true_and, value]
    · simp [mem]
  simp only [priorPinScore, fixedPriorScore, Option.map_some, Option.getD_some]
  congr 1

private theorem fixedPublic_map_pin {A B : Type} (P : OracleComp MixedPublicReads A) (f : A → B)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    fixedPublic sha shake (f <$> P) = f <$> fixedPublic sha shake P := by
  simp only [fixedPublic, fixedMixedShake, simulateQ_map]

private theorem mixedRoleLog_fixed (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (root : BindingDigest)
    (roles : List (Option SMRound)) :
    fixedPublic sha shake (runWallet keys (readRoleLog walletRead root roles) logs) =
      pure (pinRoleLog sha root roles,logs) := by
  induction roles with
  | nil => rfl
  | cons role rest ih =>
    have one (k : ByteArray) : fixedPublic sha shake (runWallet keys (walletRead k) logs) =
        pure (sha k,logs) := rfl
    simp only [readRoleLog, walletBind, fixedPublic_bind, one, pure_bind, ih, pinRoleLog, List.map_cons]
    rfl

private def centerOfPair (x : BindingDigest × BindingDigest) : Center := ⟨x.1,x.2⟩

private theorem fixedPublic_walletPriorPin (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (pk : I.PK) (nonce : ByteArray) (client : OracleComp (WalletClient honest) ByteArray)
    (before : List PrefixHashRead) (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    fixedPublic sha shake
      (Prod.fst <$> runWallet keys (walletPriorPin base I req full v parsed p pk nonce client before) logs) =
      (fun z => fixedPriorScore p limbs base.transfer.reps before sha z.1.forkCenter) <$>
        fixedPublic sha shake (runWallet keys (registeredRow base I v parsed req full p pk nonce client) logs) := by
  simp only [walletPriorPin, walletBind, fixedPublic_map_pin, fixedPublic_bind, map_bind]
  rw [map_eq_bind_pure_comp]
  apply bind_congr
  intro z
  cases h : z.1.forkCenter with
  | none =>
    change Prod.fst <$> fixedPublic sha shake (runWallet keys (pure false) z.2) =
      pure (fixedPriorScore p limbs base.transfer.reps before sha z.1.forkCenter)
    rw [h]
    rfl
  | some c =>
    have mapped : ∀ {A B : Type} (P : OracleComp (WalletClient honest) A) (f : A → B),
        runWallet keys (f <$> P) z.2 = (fun r => (f r.1,r.2)) <$> runWallet keys P z.2 := by
      intro A B P f
      simp only [runWallet, simulateQ_map, StateT.run_map]
    simp [h, fixedPriorScore, mapped, fixedPublic_map_pin, mixedRoleLog_fixed]

private theorem fixedPublic_priorScore_of_center {A PK Nonce : Type}
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (source : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (tail : ByteArray → Option DeviceBindingTailBytes) (a : A) (nonce : Nonce)
    (before : List PrefixHashRead) (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (agrees : ShaReadsAgree sha before) :
    let finish := registeredAllPinPass base encode produce p issuerKey request source tail (fieldRounds p) a nonce
    ((fun z => (z.1.map (fun x => priorPinScore p limbs base.transfer.reps before (centerOfPair x) z.2)).getD false) <$>
      fixedPublic sha shake (recordPrefixFrom finish before)) =ᵈ
      (fun z => fixedPriorScore p limbs base.transfer.reps before sha (z.map centerOfPair)) <$>
        fixedPublic sha shake finish := by
  intro finish
  conv in (fixedPublic sha shake finish) => rw [← recordPrefixFrom_forget_eq finish before]
  rw [fixedPublic_map_pin, Functor.map_map]
  simp only [map_eq_bind_pure_comp]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  rintro ⟨_ | pair,after⟩ hz
  · exact EvalDistEq.rfl
  · obtain ⟨root,seed⟩ := pair
    let c : Center := ⟨root,seed⟩
    have read := fixedPublic_record_sha (registeredAllPinPass base encode produce p issuerKey request source tail
      (fieldRounds p) a nonce) sha shake before agrees _ hz
    have entered := registeredAllPinPass_roleSeeds_present base encode produce p issuerKey request source tail
      (fieldRounds p) a nonce before after c (fixedPublic_support sha shake _ hz)
    have exactSeed (role : Option SMRound) (mem : role ∈ fieldRounds p) :
        PrefixHashRead.shaAt (roleSeedAddress c.binding role) after = some (sha (roleSeedAddress c.binding role)) := by
      obtain ⟨d,h⟩ := entered role mem
      obtain rfl : sha (roleSeedAddress c.binding role) = d := read _ _ (PrefixHashRead.shaAt_mem h)
      exact h
    simpa [Function.comp_def, centerOfPair, c] using EvalDistEq.of_evalDist_eq
      (congrArg (fun b => evalDist (pure b : ProbComp Bool))
        (priorPinScore_replace_log p limbs base.transfer.reps before after sha c exactSeed))

variable {controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)

/-- The physical registered program, with the actual prior memo tables
retained and the original's pinned-address test executed after the rows. -/
noncomputable def registeredNativePriorPinGame (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (S T U V : Nat) : ProbComp Bool := do
  let z ← runPublic (MultiUser.run keys
    (registeredPrefixPortsRecorded I schema choose pre (Nonce := Nonce) (honestPublicKey ∘ keys)) logs) (fun _ => none)
  match z.1.1.1.1 with
  | none => pure false
  | some (ctx,n) =>
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredRawRows_priorPin base I req full v parsed keys p ctx.issuerKey (encode n).val
        (wallet ctx.walletState n) S T U V z.1.1.2 z.1.2 z.1.1.1.2) z.2

private noncomputable def mixedNativePriorPinGame (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) : OracleComp MixedPublicReads Bool := do
  let (prepared,before) ← registeredSetupRecorded I schema choose pre (Nonce := Nonce) (honestPublicKey ∘ keys)
  match prepared with
  | none => pure false
  | some (ctx,n) => Prod.fst <$> runWallet keys (walletPriorPin base I req full v parsed
      p ctx.issuerKey (encode n).val (wallet ctx.walletState n) before) logs

/-- The recorded projection accounts for every setup read, and the native
oldest-row marginal can be scored in the resulting logical mixed experiment. -/
theorem registeredNativePriorPinGame_mixed (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (S T U V : Nat) :
    registeredNativePriorPinGame base I req full v parsed schema choose pre wallet encode keys logs p S T U V =ᵈ
      runMixedPublic (mixedNativePriorPinGame base I req full v parsed schema choose pre wallet encode keys logs p)
        (fun _ => none) := by
  let tag : ByteArray ↪ ByteArray := ReplayTable.baseTag.trans ReplayTable.addressMap
  let setup := registeredSetupRecorded I schema choose pre (Nonce := Nonce) (honestPublicKey ∘ keys)
  let score : ((Option (PublicPrefix schema I.PK BlsG1 State honest controlled × Nonce) × List PrefixHashRead) ×
      Cache) × LocalShakeCache → ProbComp Bool := fun z =>
    match z.1.1.1 with
    | none => pure false
    | some (ctx,n) => (fun b => b.1.1.1) <$> evalMixed (runWallet keys
        (walletPriorPin base I req full v parsed p ctx.issuerKey (encode n).val (wallet ctx.walletState n) z.1.1.2) logs)
          z.1.2 z.2
  have tagEq : (tag : ByteArray → ByteArray) = replayAddress 0 := rfl
  have label := evalMixed_label_pullback tag setup (fun _ => none) (fun _ => none)
  have joined := translatedMixed_live (replayAddress 0) keys setup logs (fun _ => none) (fun _ => none)
  let audit : (((Option (PublicPrefix schema I.PK BlsG1 State honest controlled × Nonce) × List PrefixHashRead) ×
      Logs honest) × Cache) × LocalShakeCache → ProbComp Bool := fun z =>
    match z.1.1.1.1 with
    | none => pure false
    | some (ctx,n) =>
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredRawRows_priorPin base I req full v parsed keys p ctx.issuerKey (encode n).val
          (wallet ctx.walletState n) S T U V z.2 z.1.1.2 z.1.1.1.2) z.1.2
  have join := congrArg (fun result => result >>= audit) joined
  simp only [bind_map_left] at join
  let original := runPublic (MultiUser.run keys (simulateQ (translatePort (replayAddress 0))
    (localRun (simulateQ mixedWalletPort setup) (fun _ => none))) logs) (fun _ => none)
  change (original >>= fun z => audit (((z.1.1.1,z.1.2),z.2),z.1.1.2)) =ᵈ _
  rw [join]
  refine EvalDistEq.trans (my := evalMixed (simulateQ (labelMixedPort (replayAddress 0)) setup) (fun _ => none)
    (fun _ => none) >>= fun z => score ((z.1.1, ReplayTable.pullback tag z.1.2),z.2)) ?_ ?_
  · apply _root_.EvalDistEq.bind_right
    intro z
    cases h : z.1.1.1 with
    | none => simp [audit, score, h]
    | some prepared =>
      obtain ⟨ctx,n⟩ := prepared
      have restrict : ReplayTable.pullback tag z.1.2 = (fun k => z.1.2 (replayAddress 0 k)) := rfl
      simp only [audit, score, h, restrict]
      exact registeredRawRows_priorPin_fromCache base I req full v parsed keys p ctx.issuerKey (encode n).val
        (wallet ctx.walletState n) S T U V z.2 logs z.1.1.2 z.1.2
  · rw [← bind_map_left, ← tagEq, label, ReplayTable.pullback_empty]
    rw [frozenMixed_projection, mixedNativePriorPinGame, evalMixed_bind, map_bind]
    apply _root_.EvalDistEq.bind_right
    intro z
    cases h : z.1.1.1 with
    | none => simp [h, score, evalMixed]
    | some prepared =>
      obtain ⟨ctx,n⟩ := prepared
      simp only [score, h, evalMixed_map, Functor.map_map]
      exact EvalDistEq.rfl

private noncomputable def priorTraceScore {A Nonce : Type} (p : Profile) (limbs reps : Nat)
    (z : A × Option (Nonce × Option (BindingDigest × BindingDigest)) × List PrefixHashRead × List PrefixHashRead) : Bool :=
  match z.2.1 with
  | some (_,some (root,seed)) => priorPinScore p limbs reps z.2.2.1 ⟨root,seed⟩ z.2.2.2
  | _ => false

private theorem mixedNativePriorPinGame_recorded (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (tail : ByteArray → Option DeviceBindingTailBytes)
    (addresses : NativeCenterAddresses base I v parsed req tail) :
    runMixedPublic (mixedNativePriorPinGame base I req full v parsed schema choose pre wallet encode keys logs p)
        (fun _ => none) =ᵈ
      priorTraceScore p limbs base.transfer.reps <$>
        runMixedPublic (registeredPriorPinTrace base I schema choose pre wallet encode req full keys logs p tail)
          (fun _ => none) := by
  let trace := registeredPriorPinTrace base I schema choose pre wallet encode req full keys logs p tail
  have moveMap : runMixedPublic (priorTraceScore p limbs base.transfer.reps <$> trace) (fun _ => none) =
      priorTraceScore p limbs base.transfer.reps <$> runMixedPublic trace (fun _ => none) := by
    simp only [frozenMixed_projection, evalMixed_map, Functor.map_map]
  rw [← moveMap]
  apply mixed_fixed_law
  intro sha shake
  simp only [mixedNativePriorPinGame, trace, registeredPriorPinTrace, registeredSetupRecorded,
    recordPrefixAndRun, fixedPublic_map_pin, fixedPublic_bind, map_bind, bind_assoc]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  rintro ⟨_ | ctx,before⟩ hz
  · simp [independentNonceSuffix, recordPrefixFrom, fixedPublic, fixedMixedShake, priorTraceScore]
  · have consistent := fixedPublic_record_sha (publicPrefix I schema choose pre (honestPublicKey ∘ keys))
      sha shake [] (by simp [ShaReadsAgree]) (some ctx,before) hz
    simp only [independentNonceSuffix, recordPrefixFrom_bind, recordPrefixFrom_coins, recordPrefixFrom_map,
      fixedPublic_bind, fixedPublic_map_pin, bind_map_left, bind_assoc, fixedPublic_coins]
    apply _root_.EvalDistEq.bind_right
    intro nonce
    have pureLaw {A : Type} (a : A) : fixedPublic sha shake (pure a : OracleComp MixedPublicReads A) = pure a := rfl
    simp only [pureLaw, pure_bind, map_pure, bind_pure_comp, priorTraceScore]
    have row := registeredRow_center_eq_pinPass base I v parsed req full encode tail addresses
      p ctx.issuerKey nonce (fieldRounds p) (wallet ctx.walletState nonce) keys logs sha shake
    have same := fixedPublic_priorScore_of_center base encode
      (fun _ : Unit => fun n => Prod.fst <$> runWallet keys (wallet ctx.walletState n) logs)
      p (fun _ => ctx.issuerKey) req full tail () nonce before sha shake consistent
    rw [fixedPublic_walletPriorPin base I req full v parsed keys logs p ctx.issuerKey (encode nonce).val
      (wallet ctx.walletState nonce) before sha shake]
    let finish := registeredAllPinPass base encode
      (fun _ : Unit => fun n => Prod.fst <$> runWallet keys (wallet ctx.walletState n) logs)
      p (fun _ => ctx.issuerKey) req full tail (fieldRounds p) () nonce
    refine EvalDistEq.trans (my := (fun z => fixedPriorScore p limbs base.transfer.reps before sha
      (z.map centerOfPair)) <$> fixedPublic sha shake finish) ?_ ?_
    · change _ =ᵈ (fun z => fixedPriorScore p limbs base.transfer.reps before sha (z.map centerOfPair)) <$>
        fixedPublic sha shake (registeredAllPinPass base encode
          (fun (_ : Unit) _ => Prod.fst <$> runWallet keys (wallet ctx.walletState nonce) logs)
          p (fun _ => ctx.issuerKey) req full tail (fieldRounds p) () nonce)
      rw [← row, fixedPublic_map_pin, Functor.map_map]
      have projection : (fun z : LayoutRow base × Logs honest =>
          fixedPriorScore p limbs base.transfer.reps before sha z.1.forkCenter) =
          (fun z => fixedPriorScore p limbs base.transfer.reps before sha
            ((z.1.forkCenter.map (fun c => (c.binding,c.bbsSeed))).map centerOfPair)) := by
        funext z
        rcases z.1.forkCenter with _ | ⟨root,seed⟩ <;> rfl
      rw [projection]
    · have projection : (fun z : Option (BindingDigest × BindingDigest) × List PrefixHashRead =>
          (z.1.map (fun x => priorPinScore p limbs base.transfer.reps before (centerOfPair x) z.2)).getD false) =
          (fun z => match some (nonce,z.1) with
            | some (_,some (root,seed)) => priorPinScore p limbs base.transfer.reps before ⟨root,seed⟩ z.2
            | _ => false) := by
        funext z
        rcases z.1 with _ | ⟨root,seed⟩ <;> rfl
      dsimp only at same
      rw [projection] at same
      exact same.symm

/-- All four prior-address terms for the actual native registered experiment.
The square-bracketed budget counts the original wallet, one full reader,
three base SHA reads and one B0 read per distinct field role. -/
theorem registeredNativePriorPinGame_le (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (S T U V : Nat) (tail : ByteArray → Option DeviceBindingTailBytes)
    (addresses : NativeCenterAddresses base I v parsed req tail)
    (encodeInj : Function.Injective encode)
    (sameNonce : ∀ p pk n, (req p pk (encode n).val).nonce = (encode n).val)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (fits : limbs * base.transfer.reps ≤ 65536) (qKeys qIssue h s r : Nat)
    (keyBound : IsQueryBoundP (choose (honestPublicKey ∘ keys)) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (full p pk (encode n).val wire) (fun _ => True) r)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let qPre := qKeys + qIssue
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    Pr{let z ← registeredNativePriorPinGame base I req full v parsed schema choose pre wallet encode keys logs p S T U V}[z = true] ≤
      (qPre : ℝ≥0∞) * ν + ((qPre : ℝ≥0∞) * ν + (qOriginal : ℝ≥0∞) *
        (((9 * qPre : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
  intro qPre qOriginal
  have law := (registeredNativePriorPinGame_mixed base I req full v parsed schema choose pre wallet encode keys logs p S T U V).trans
    (mixedNativePriorPinGame_recorded base I req full v parsed schema choose pre wallet encode keys logs p tail addresses)
  rw [law.prEvent_eq, prEvent_map]
  refine (prEvent_mono _ _ _ (fun z hz => ?_)).trans
    (registeredPriorPinTrace_le base I schema choose pre wallet encode req full keys logs p tail encodeInj sameNonce
      pairing bp2 fits qKeys qIssue h s r keyBound issueBound walletBound signBound sourceBound ν point)
  rcases view : z.2.1 with _ | ⟨nonce,_ | ⟨root,seed⟩⟩
  · simp [priorTraceScore, view] at hz
  · simp [priorTraceScore, view] at hz
  · exact ⟨nonce,root,seed,rfl,by simpa [priorTraceScore, priorPinScore, view] using hz⟩

end DeviceBinding.AnonymousEnrollment.Search
