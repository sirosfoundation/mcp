-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredScheduleCost
import DeviceBinding.AnonymousDigestRegistered
import DeviceBinding.AnonymousBaseByteForgery
import DeviceBinding.AnonymousScheduleShakeCost
import DeviceBinding.AnonymousRegisteredExperiment

/-! # Exact registered prefix accounting and the final native scan -/

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding Signing.ReplayAuxiliary

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private theorem prefixCoins_shaFree {honest : Nat} {A : Type} (P : ProbComp A) :
    IsQueryBoundP (liftComp P (Ports honest)) (fun q => q.isRight = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp)) (fun r _ => ih r)

private theorem mixedLocal_shaBudget {honest : Nat} {A : Type} (P : OracleComp MixedPublicReads A)
    (q : Nat) (bounded : IsQueryBoundP P prefixHashQuery q) (cache : LocalShakeCache) :
    IsQueryBoundP (localRun (simulateQ (mixedWalletPort (honest := honest)) P) cache) (fun u => u.isRight = true) q := by
  unfold localRun
  rw [← QueryImpl.simulateQ_compose]
  refine bounded.simulateQ_run_StateT_of_step (fun t st => ?_) cache
  rcases t with (n | key) | addr
  · simp only [QueryImpl.apply_compose, mixedWalletPort, simulateQ_spec_query, localStep, StateT.run_lift, prefixHashQuery, ↓reduceIte]
    exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [QueryImpl.apply_compose, mixedWalletPort, simulateQ_spec_query, localStep, StateT.run_lift, prefixHashQuery, ↓reduceIte]
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [QueryImpl.apply_compose, mixedWalletPort, simulateQ_spec_query, localStep, StateT.run, prefixHashQuery, ↓reduceIte]
    split
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_bind (n := 0) (m := 1) (prefixCoins_shaFree _) (fun _ _ => isQueryBoundP_pure _ _ _)

private theorem mixed_noSigning {honest : Nat} {A : Type} (P : OracleComp MixedPublicReads A) :
    IsQueryBoundP (simulateQ (mixedWalletPort (honest := honest)) P) (fun q => baseCost Sum.isRight q = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, ← Nat.zero_add 0]
    rcases q with (n | msg) | addr <;> exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp [baseCost]))
      (fun r _ => ih r)

private theorem translated_shaBudget {honest : Nat} {A : Type} (label : ByteArray → ByteArray)
    (P : OracleComp (Ports honest) A) (q : Nat) (bounded : IsQueryBoundP P (fun t => t.isRight = true) q) :
    IsQueryBoundP (simulateQ (translatePort label) P) (fun t => t.isRight = true) q := by
  apply bounded.simulateQ_of_step
  · rintro (_ | k) h
    · cases h
    · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · rintro ((n | ⟨i,m⟩) | _) h
    · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp)
    · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp)
    · exact (h rfl).elim

private theorem translated_nativeSignBudget {honest : Nat} {A : Type} (label : ByteArray → ByteArray)
    (P : OracleComp (Ports honest) A) (q : Nat) (bounded : IsQueryBoundP P (fun t => nativeSignCost t = true) q) :
    IsQueryBoundP (simulateQ (translatePort label) P) (fun t => nativeSignCost t = true) q := by
  apply bounded.simulateQ_of_step
  · rintro ((n | ⟨i,m⟩) | _) h
    · cases h
    · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
    · cases h
  · rintro ((n | ⟨i,m⟩) | _) h
    · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [nativeSignCost,baseCost])
    · exact (h rfl).elim
    · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [nativeSignCost,baseCost])

variable {honest controlled limbs N L width : Nat} {G1 State Nonce : Type}
variable [SampleableType Nonce]
variable (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
local notation "Ctx" => SetupContext schema I.PK G1 Nonce State honest controlled

private noncomputable def registeredSetupMixed (pub : Fin honest → PublicKey) : OracleComp MixedPublicReads Ctx := do
  let (prepared,reads) ← recordPrefix (publicPrefix I schema choose pre pub)
  match prepared with
  | none => pure none
  | some p => do
    let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
    pure (some (p,nonce,reads))

private theorem registeredSetupMixed_eq (pub : Fin honest → PublicKey) :
    registeredSetup I schema choose pre (Nonce := Nonce) pub =
      simulateQ mixedWalletPort (registeredSetupMixed I schema choose pre pub) := by
  simp only [registeredSetup, registeredSetupMixed, simulateQ_bind]
  apply bind_congr
  rintro ⟨_ | p, reads⟩
  · rfl
  · simp only [simulateQ_bind, simulateQ_pure]

private theorem registeredSetupMixed_budget (pub : Fin honest → PublicKey) (qKeys qIssue : Nat)
    (keyBound : IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue) :
    IsQueryBoundP (registeredSetupMixed I schema choose pre (Nonce := Nonce) pub) prefixHashQuery (qKeys+qIssue) := by
  unfold registeredSetupMixed
  apply isQueryBoundP_bind (m := 0)
  · rw [← isQueryBoundP_map_iff (f := Prod.fst), recordPrefix_forget]
    exact publicPrefix_budget I schema choose pre pub qKeys qIssue keyBound issueBound
  · rintro ⟨_ | s, reads⟩ _
    · exact isQueryBoundP_pure _ _ 0
    · exact isQueryBoundP_bind (n := 0) (m := 0) (liftCoins_budget _) (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- The actual native registered prefix, with one shared physical SHA table
and a local SHAKE cache that will be passed into the replay schedule. -/
noncomputable def registeredPrefixPorts (pub : Fin honest → PublicKey) : OracleComp (Ports honest) (Ctx × LocalShakeCache) :=
  simulateQ (translatePort (replayAddress 0))
    (localRun (registeredSetup I schema choose pre pub) (fun _ => none))

/-- Every mixed registration/issuance read pays at most one raw SHA.
The nonce and issuer key use only private coins. -/
theorem registeredPrefixPorts_shaBudget (pub : Fin honest → PublicKey) (qKeys qIssue : Nat)
    (keyBound : IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue) :
    IsQueryBoundP (registeredPrefixPorts I schema choose pre (Nonce := Nonce) pub) (fun t => t.isRight = true) (qKeys+qIssue) := by
  apply translated_shaBudget
  rw [registeredSetupMixed_eq]
  exact mixedLocal_shaBudget _ _ (registeredSetupMixed_budget I schema choose pre pub qKeys qIssue keyBound issueBound) _

/-- Issuance is local to the configured issuer. The native prefix makes no
ECDSA request to any honest signer handle. -/
theorem registeredPrefixPorts_noSigning (pub : Fin honest → PublicKey) :
    IsQueryBoundP (registeredPrefixPorts I schema choose pre (Nonce := Nonce) pub) (fun t => nativeSignCost t = true) 0 := by
  apply translated_nativeSignBudget
  apply localRun_signBudget
  rw [registeredSetupMixed_eq]
  exact mixed_noSigning _

private theorem translated_reachable {honest : Nat} {A : Type} (label : ByteArray → ByteArray)
    (P : OracleComp (Ports honest) A) {z : A} (seen : z ∈ support (simulateQ (translatePort label) P)) :
    z ∈ support P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simpa only [simulateQ_pure] using seen
  | query_bind q cont ih =>
    rw [simulateQ_bind, mem_support_bind_iff] at seen
    obtain ⟨answer, _, reached⟩ := seen
    rw [mem_support_bind_iff]
    exact ⟨answer, by simp, ih answer reached⟩

theorem registeredPrefixPorts_shakeGrowth (pub : Fin honest → PublicKey) (qKeys qIssue : Nat)
    (keyBound : IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    {z : Ctx × LocalShakeCache} (seen : z ∈ support (registeredPrefixPorts I schema choose pre pub)) :
    ShakeGrowth (fun _ => none) z.2 (qKeys+qIssue) := by
  have first := translated_reachable _ _ seen
  apply localRun_shakeGrowth _ _ _ _ first
  rw [registeredSetupMixed_eq]
  apply IsQueryBoundP.of_imp _ (mixedPublicBudget _ _ (registeredSetupMixed_budget I schema choose pre pub qKeys qIssue
    keyBound issueBound))
  intro t counted
  rcases t with t | (_ | t) <;> simp_all [Search.asksShake,publicCost,auxCost]

/-- An issuance handler can append at most one successful credential for
each ordinary issuance request. Failed registration and refused issues make
no append. Public SHA and SHAKE do not spend this issuance allowance. -/
theorem issueStep_completed_le {A : Type} (key : I.K) (reg : Registry honest controlled)
    (P : OracleComp (IssueClient honest controlled L G1) A) (q : Nat)
    (bounded : IsQueryBoundP P (fun t => t.isRight = true) q) (issued : List (Issuance reg schema))
    {z : A × List (Issuance reg schema)}
    (seen : z ∈ support ((simulateQ (issueStep I key reg schema) P).run issued)) :
    z.2.length ≤ issued.length + q := by
  induction P using OracleComp.inductionOn generalizing q issued with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at seen
    rw [seen]
    exact Nat.le_add_right _ _
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at seen
    cases t with
    | inl t =>
      simp only [issueStep, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at seen
      obtain ⟨r, _, next⟩ := seen
      exact ih r q (by simpa using bounded.2 r) issued next
    | inr request =>
      obtain ⟨owner,messages⟩ := request
      have positive : 0 < q := bounded.1.resolve_left (fun h => h rfl)
      have rest (r : Option (G1 × BLSScalar)) := bounded.2 r
      simp only [issueStep] at seen
      split at seen
      · simp only [StateT.run_pure, pure_bind] at seen
        exact (ih none (q-1) (by simpa using rest none) issued seen).trans (by omega)
      · split at seen
        · simp only [StateT.run_pure, pure_bind] at seen
          exact (ih none (q-1) (by simpa using rest none) issued seen).trans (by omega)
        · rename_i entry _ signature _
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] at seen
          have reached := ih (some signature) (q-1) (by simpa using rest (some signature)) _ seen
          simp only [List.length_cons] at reached
          omega

/-- The successful issuance history retained by the exact adaptive prefix
is bounded by the pre-nonce issuance request budget. -/
theorem publicPrefix_issuedBudget (pub : Fin honest → PublicKey) (q : Nat)
    (bounded : ∀ pk owners, IsQueryBoundP (pre pk owners) (fun t => t.isRight = true) q)
    (ctx : PublicPrefix schema I.PK G1 State honest controlled)
    (seen : some ctx ∈ support (publicPrefix I schema choose pre pub)) : ctx.issued.length ≤ q := by
  simp only [publicPrefix, mem_support_bind_iff] at seen
  obtain ⟨keys, _, chosen⟩ := seen
  split at chosen
  · simp at chosen
  · rename_i reg registered
    simp only [mem_support_bind_iff] at chosen
    obtain ⟨key, _, out, passed, eq⟩ := chosen
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at eq
    subst ctx
    simpa only [List.length_nil, Nat.zero_add] using issueStep_completed_le I schema key reg _ q (bounded _ _) [] passed

private theorem localRun_reachable {honest : Nat} {B : Type} (P : OracleComp (WalletClient honest) B)
    (cache : LocalShakeCache) {z : B × LocalShakeCache} (seen : z ∈ support (localRun P cache)) :
    z.1 ∈ support P := by
  induction P using OracleComp.inductionOn generalizing cache with
  | pure _ =>
    simp only [localRun, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at seen
    rw [seen]
    simp
  | query_bind q cont ih =>
    simp only [localRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at seen
    obtain ⟨⟨answer, cache'⟩, _, reached⟩ := seen
    rw [mem_support_bind_iff]
    exact ⟨answer, by simp, ih answer cache' reached⟩

private theorem mixedWallet_reachable {honest : Nat} {B : Type} (P : OracleComp MixedPublicReads B) {z : B}
    (seen : z ∈ support (simulateQ (mixedWalletPort (honest := honest)) P)) : z ∈ support P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using seen
  | query_bind q cont ih =>
    rw [simulateQ_bind, mem_support_bind_iff] at seen
    obtain ⟨answer, _, reached⟩ := seen
    rw [mem_support_bind_iff]
    exact ⟨answer, by simp, ih answer reached⟩

theorem registeredPrefixPorts_issuedBudget (pub : Fin honest → PublicKey) (q : Nat)
    (bounded : ∀ pk owners, IsQueryBoundP (pre pk owners) (fun t => t.isRight = true) q)
    (ctx : PublicPrefix schema I.PK G1 State honest controlled) (nonce : Nonce)
    (prior : List PrefixHashRead) (shake : LocalShakeCache)
    (seen : (some (ctx,nonce,prior),shake) ∈ support (registeredPrefixPorts I schema choose pre pub)) :
    ctx.issued.length ≤ q := by
  have localSeen := localRun_reachable _ _ (translated_reachable _ _ seen)
  rw [registeredSetupMixed_eq] at localSeen
  have main := mixedWallet_reachable _ localSeen
  simp only [registeredSetupMixed, mem_support_bind_iff] at main
  obtain ⟨⟨_ | issued, records⟩, setupSeen, after⟩ := main
  · simp at after
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at after
    obtain ⟨_, _, rfl, _, _⟩ := after
    apply publicPrefix_issuedBudget I schema choose pre pub q bounded ctx
    rw [← recordPrefix_forget (publicPrefix I schema choose pre pub), support_map]
    exact ⟨(some ctx,records), setupSeen, rfl⟩

section RegisteredScan

variable (base : BbsEphRequest limbs N L) (issuer : Issuer BLSScalar BlsG1 L)
variable (sch : Schema L width limbs)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer issuer base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → issuer.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → issuer.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (selectKeys : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (issue : issuer.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray) (encode : Nonce → ByteArray)

local notation "Setup" => PublicPrefix sch issuer.PK BlsG1 State honest controlled
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Pair" => PhysicalPair BlsG1 (SelectedOutput base) L limbs base.transfer.reps

/-- The native registered setup is executed once, threading its local SHAKE
cache into the ordinary compiled rows. Selecting a physical pair is pure. -/
noncomputable def registeredSchedulePair (p : Profile) (S T U V : Nat) (words : Fin S → Prefix128)
    (extract : Setup → Nonce → List PrefixHashRead → List Row → Option Pair) :
    PairProducer honest BlsG1 (SelectedOutput base) L limbs base.transfer.reps := fun pub => do
  let (ctx,shake) ← registeredPrefixPorts issuer sch selectKeys issue (Nonce := Nonce) pub
  match ctx with
  | none => pure none
  | some (st,n,prior) => do
    let rows ← compiled (registeredRows base issuer v parsed req full p st.issuerKey (encode n) (wallet st.walletState n)
      S T U V words shake) (fun _ => none)
    pure (extract st n prior rows.1.1)

theorem registeredSchedulePair_signBudget (p : Profile) (S T U V : Nat) (words : Fin S → Prefix128)
    (extract : Setup → Nonce → List PrefixHashRead → List Row → Option Pair) (pub : Fin honest → PublicKey)
    (s : Nat) (bounded : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (registeredSchedulePair base issuer sch v parsed req full selectKeys issue wallet encode
      p S T U V words extract pub) (fun q => nativeSignCost q = true) (passCount p limbs S T U V*s) := by
  unfold registeredSchedulePair
  rw [← Nat.zero_add (passCount p limbs S T U V*s)]
  apply isQueryBoundP_bind (registeredPrefixPorts_noSigning issuer sch selectKeys issue (Nonce := Nonce) pub)
  rintro ⟨_ | ⟨st,n,prior⟩,shake⟩ _
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind (m := 0) (registeredRows_signBudget base issuer v parsed req full p st.issuerKey (encode n)
      (wallet st.walletState n) S T U V words shake _ s (bounded st.walletState n)) (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- SHA budget of the exact native setup and compiled registered rows,
including the route selection and the direct SHA of signing requests. -/
theorem registeredSchedulePair_shaBudget (p : Profile) (S T U V : Nat) (words : Fin S → Prefix128)
    (extract : Setup → Nonce → List PrefixHashRead → List Row → Option Pair) (pub : Fin honest → PublicKey)
    (qKeys qIssue h s r rNative : Nat)
    (keysBound : IsQueryBoundP (selectKeys pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (issue pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk nonce wire, IsQueryBoundP (full p pk nonce wire) (fun _ => True) r)
    (nativeBound : ∀ out, IsQueryBoundP (registeredVerifierReads (profile := p) base.pedersen v parsed out)
      (fun _ => True) rNative) :
    IsQueryBoundP (registeredSchedulePair base issuer sch v parsed req full selectKeys issue wallet encode p S T U V words extract pub)
      (fun q => q.isRight = true) ((qKeys+qIssue)+(passCount p limbs S T U V*(3*(h+2*r+rNative+2)+s)+fieldRoleCount p*U)) := by
  unfold registeredSchedulePair
  apply isQueryBoundP_bind (registeredPrefixPorts_shaBudget issuer sch selectKeys issue (Nonce := Nonce) pub qKeys qIssue
    keysBound issueBound)
  rintro ⟨_ | ⟨st,n,prior⟩,shake⟩ _
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind (m := 0) (registeredRows_shaBudget base issuer v parsed req full p st.issuerKey (encode n)
      (wallet st.walletState n) S T U V words shake _ h s r rNative (walletBound st.walletState n) (signBound st.walletState n)
      (sourceBound _ _) nativeBound) (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- The ordinary scan sees the physical base address and true per-key log.
It adds one direct SHA at most, and no ordinary signing calls. -/
theorem registeredScheduleScan_budgets (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat) (words : Fin S → Prefix128)
    (extract : Setup → Nonce → List PrefixHashRead → List Row → Option Pair) (pub : Fin honest → PublicKey)
    (qKeys qIssue h s r rNative : Nat)
    (keysBound : IsQueryBoundP (selectKeys pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (issue pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk nonce wire, IsQueryBoundP (full p pk nonce wire) (fun _ => True) r)
    (nativeBound : ∀ out, IsQueryBoundP (registeredVerifierReads (profile := p) base.pedersen v parsed out)
      (fun _ => True) rNative) :
    let produce := registeredSchedulePair base issuer sch v parsed req full selectKeys issue wallet encode p S T U V words extract
    let scan := scanClient (profile := p) base.pedersen v valid (basePairProducer produce) pub
    IsQueryBoundP scan (fun q => nativeSignCost q = true) (passCount p limbs S T U V*s) ∧
    IsQueryBoundP scan (fun q => q.isRight = true)
      ((qKeys+qIssue)+(passCount p limbs S T U V*(3*(h+2*r+rNative+2)+s)+fieldRoleCount p*U)+1) := by
  intro produce scan
  constructor
  · apply scanClient_signBudget
    rw [basePairProducer, isQueryBoundP_map_iff]
    exact registeredSchedulePair_signBudget base issuer sch v parsed req full selectKeys issue wallet encode
      p S T U V words extract pub s signBound
  · apply scanClient_shaBudget
    rw [basePairProducer, isQueryBoundP_map_iff]
    exact registeredSchedulePair_shaBudget base issuer sch v parsed req full selectKeys issue wallet encode
      p S T U V words extract pub qKeys qIssue h s r rNative keysBound issueBound walletBound signBound sourceBound nativeBound

/-- Bound the new SHAKE cells jointly across the adaptive prefix and all
registered rows. The final scan does not run a SHAKE interpreter. -/
theorem registeredPrefixThenRows_shakeGrowth (p : Profile) (S T U V : Nat) (words : Fin S → Prefix128)
    (pub : Fin honest → PublicKey) (st : Setup) (nonce : Nonce) (prior : List PrefixHashRead) (initial : LocalShakeCache)
    (qKeys qIssue h r : Nat)
    (keysBound : IsQueryBoundP (selectKeys pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (issue pk owners) issuePrefixHashQuery qIssue)
    (walletBound : IsQueryBoundP (wallet st.walletState nonce) Search.asksShake h)
    (sourceBound : ∀ wire, IsQueryBoundP (full p st.issuerKey (encode nonce) wire) (fun t => t.isRight = true) r)
    (setupReached : (some (st,nonce,prior),initial) ∈
      support (registeredPrefixPorts issuer sch selectKeys issue pub))
    {z : (List Row × fixedTape.World × LocalShakeCache) × Cache honest}
    (rowsReached : z ∈ support (compiled (registeredRows base issuer v parsed req full p st.issuerKey (encode nonce)
      (wallet st.walletState nonce) S T U V words initial) (fun _ => none))) :
    ShakeGrowth (fun _ => none) z.1.2.2 ((qKeys+qIssue)+passCount p limbs S T U V*(h+2*r+1)) := by
  exact (registeredPrefixPorts_shakeGrowth issuer sch selectKeys issue pub qKeys qIssue keysBound issueBound
    setupReached).trans (registeredRows_shakeGrowth base issuer v parsed req full p _ _ _ S T U V words initial _ h r
      walletBound sourceBound rowsReached)

private theorem replacementCoins_noSigning {B : Type} (P : ProbComp B) :
    IsQueryBoundP (liftComp P (Ports honest)) (fun t => nativeSignCost t = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp [nativeSignCost,baseCost])) (fun r _ => ih r)

/-- Bound the actual evidence producer, including private replacement draws.
Only its completed registered wallet passes can invoke the ordinary signer. -/
theorem registeredReplayClient_signBudget (p : Profile) (S T U V : Nat) (pub : Fin honest → PublicKey)
    (s : Nat) (bounded : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (registeredReplayClient base issuer v parsed req full sch selectKeys issue encode wallet p S T U V pub)
      (fun q => nativeSignCost q = true) (passCount p limbs S T U V*s) := by
  unfold registeredReplayClient
  rw [← Nat.zero_add (passCount p limbs S T U V*s)]
  apply isQueryBoundP_bind (registeredPrefixPorts_noSigning issuer sch selectKeys issue (Nonce := Nonce) pub)
  rintro ⟨_ | ⟨st,n,prior⟩,shake⟩ _
  · exact isQueryBoundP_pure _ _ _
  · rw [← Nat.zero_add (passCount p limbs S T U V*s)]
    apply isQueryBoundP_bind (replacementCoins_noSigning _)
    intro words _
    exact isQueryBoundP_bind (m := 0) (registeredRows_signBudget base issuer v parsed req full p st.issuerKey (encode n)
      (wallet st.walletState n) S T U V words shake _ s (bounded st.walletState n)) (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- Direct public SHA bound of the registered evidence producer with its
actual native readback budget. Replacement draws use local uniform coins. -/
theorem registeredReplayClient_shaBudget (p : Profile) (S T U V : Nat) (pub : Fin honest → PublicKey)
    (qKeys qIssue h s r : Nat)
    (keysBound : IsQueryBoundP (selectKeys pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (issue pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk nonce wire, IsQueryBoundP (full p pk nonce wire) (fun _ => True) r) :
    let reads := limbs*base.transfer.reps+18+nativePaQueries p
    IsQueryBoundP (registeredReplayClient base issuer v parsed req full sch selectKeys issue encode wallet p S T U V pub)
      (fun q => q.isRight = true) ((qKeys+qIssue)+(passCount p limbs S T U V*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)) := by
  intro reads
  unfold registeredReplayClient
  apply isQueryBoundP_bind (registeredPrefixPorts_shaBudget issuer sch selectKeys issue (Nonce := Nonce) pub qKeys qIssue
    keysBound issueBound)
  rintro ⟨_ | ⟨st,n,prior⟩,shake⟩ _
  · exact isQueryBoundP_pure _ _ _
  · rw [← Nat.zero_add (passCount p limbs S T U V*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)]
    apply isQueryBoundP_bind (prefixCoins_shaFree _)
    intro words _
    exact isQueryBoundP_bind (m := 0) (registeredRows_shaBudget base issuer v parsed req full p st.issuerKey (encode n)
      (wallet st.walletState n) S T U V words shake _ h s r reads (walletBound st.walletState n) (signBound st.walletState n)
      (sourceBound _ _) (registeredVerifierReads_publicBudget base.pedersen v parsed)) (fun _ _ => isQueryBoundP_pure _ _ 0)

theorem registeredReplayClient_completed (p : Profile) (S T U V : Nat) (pub : Fin honest → PublicKey)
    (evidence : RegisteredEvidence sch base issuer.PK Nonce honest controlled)
    (seen : some evidence ∈ support (registeredReplayClient base issuer v parsed req full sch selectKeys issue encode wallet p S T U V pub)) :
    evidence.rows.length = passCount p limbs S T U V := by
  simp only [registeredReplayClient, mem_support_bind_iff] at seen
  obtain ⟨⟨_ | ⟨st,n,prior⟩,shake⟩, _, reached⟩ := seen
  · simp at reached
  · simp only [mem_support_bind_iff] at reached
    obtain ⟨words, _, z, completed, eq⟩ := reached
    simp only [support_pure, Set.mem_singleton_iff] at eq
    unfold registeredEvidence at eq
    obtain ⟨row, _, he⟩ := Option.bind_eq_some_iff.mp eq.symm
    rw [← Option.some.inj he]
    exact registeredRows_completed base issuer v parsed req full p st.issuerKey (encode n) (wallet st.walletState n)
      S T U V words shake _ completed

theorem registeredReplayClient_issuedBudget (p : Profile) (S T U V : Nat) (pub : Fin honest → PublicKey)
    (qIssued : Nat) (issueBound : ∀ pk owners, IsQueryBoundP (issue pk owners) (fun t => t.isRight = true) qIssued)
    (evidence : RegisteredEvidence sch base issuer.PK Nonce honest controlled)
    (seen : some evidence ∈ support (registeredReplayClient base issuer v parsed req full sch selectKeys issue encode wallet p S T U V pub)) :
    evidence.original.issued.length ≤ qIssued := by
  simp only [registeredReplayClient, mem_support_bind_iff] at seen
  obtain ⟨⟨_ | ⟨st,n,prior⟩,shake⟩, setupSeen, reached⟩ := seen
  · simp at reached
  · simp only [mem_support_bind_iff] at reached
    obtain ⟨words, _, z, completed, eq⟩ := reached
    simp only [support_pure, Set.mem_singleton_iff] at eq
    unfold registeredEvidence at eq
    obtain ⟨row, _, he⟩ := Option.bind_eq_some_iff.mp eq.symm
    rw [← Option.some.inj he]
    exact registeredPrefixPorts_issuedBudget issuer sch selectKeys issue pub qIssued issueBound st n prior shake setupSeen

/-- Pure extraction of a physical pair from the complete native evidence,
followed by the ordinary base-address scan. -/
noncomputable def registeredReplayScan (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (extract : RegisteredEvidence sch base issuer.PK Nonce honest controlled → Option Pair) : Client honest :=
  scanClient (profile := p) base.pedersen v valid (basePairProducer fun pub => (·.bind extract) <$>
    registeredReplayClient base issuer v parsed req full sch selectKeys issue encode wallet p S T U V pub)

theorem registeredReplayScan_budgets (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (extract : RegisteredEvidence sch base issuer.PK Nonce honest controlled → Option Pair) (pub : Fin honest → PublicKey)
    (qKeys qIssue h s r : Nat)
    (keysBound : IsQueryBoundP (selectKeys pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (issue pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk nonce wire, IsQueryBoundP (full p pk nonce wire) (fun _ => True) r) :
    let reads := limbs*base.transfer.reps+18+nativePaQueries p
    let scan := registeredReplayScan base issuer sch v parsed req full selectKeys issue wallet encode p valid S T U V extract pub
    IsQueryBoundP scan (fun q => nativeSignCost q = true) (passCount p limbs S T U V*s) ∧
    IsQueryBoundP scan (fun q => q.isRight = true)
      ((qKeys+qIssue)+(passCount p limbs S T U V*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)+1) := by
  intro reads scan
  unfold scan registeredReplayScan
  constructor
  · apply scanClient_signBudget
    simp only [basePairProducer, isQueryBoundP_map_iff]
    exact registeredReplayClient_signBudget base issuer sch v parsed req full selectKeys issue wallet encode p S T U V pub
      s signBound
  · apply scanClient_shaBudget
    simp only [basePairProducer, isQueryBoundP_map_iff]
    exact registeredReplayClient_shaBudget base issuer sch v parsed req full selectKeys issue wallet encode p S T U V pub
      qKeys qIssue h s r keysBound issueBound walletBound signBound sourceBound

end RegisteredScan

/-- Count each executed native SHA request and the internal digest read of each native signing request. -/
theorem run_challengerShaBudget {A : Type} (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Ports honest) A) (logs : Logs honest) (h s : Nat)
    (shaBound : IsQueryBoundP P (fun t => t.isRight = true) h)
    (signBound : IsQueryBoundP P (fun t => nativeSignCost t = true) s) :
    IsQueryBoundP (run keys P logs) (fun t => t.isRight = true) (h+s) := by
  have both := queryBound_or P _ _ h s shaBound signBound
  refine both.simulateQ_run_StateT_of_step (fun u state => ?_) logs
  rcases u with (n | ⟨who,msg⟩) | msg
  · simp only [step, StateT.run, isQueryBoundP_map_iff, answer, Sum.isRight, nativeSignCost, baseCost,
      Bool.false_eq_true, or_self, ↓reduceIte]
    exact (isQueryBoundP_query_iff _ _ 0).2 (by simp)
  · simp only [step, StateT.run, isQueryBoundP_map_iff, answer, Sum.isRight, nativeSignCost, baseCost,
      Bool.false_eq_true, or_true, ↓reduceIte]
    apply isQueryBoundP_bind (n := 1) (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
    intro digest _
    change BindingDigest at digest
    generalize Signing.randomizedSign p256XModOrder p256Generator (keys who).val
      (InnerDigestSigning.p256Representative digest) = sign
    rw [liftComp_eq_liftM]
    exact isQueryBoundP_liftM_isRight sign
  · simp only [step, StateT.run, isQueryBoundP_map_iff, answer, Sum.isRight, nativeSignCost, baseCost, true_or, ↓reduceIte]
    exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)

/-- SHA budget of the whole native challenge, including one internal SHA
per actual ECDSA request and the challenger's own final candidate digest. -/
theorem nativeGame_shaBudget (client : Client honest) (h s : Nat)
    (shaBound : ∀ pub, IsQueryBoundP (client pub) (fun q => q.isRight = true) h)
    (signBound : ∀ pub, IsQueryBoundP (client pub) (fun q => nativeSignCost q = true) s) :
    IsQueryBoundP (program client) (fun q => q.isRight = true) (h+s+1) := by
  unfold program
  rw [← Nat.zero_add (h+s+1)]
  apply isQueryBoundP_bind (oa := liftComp (sampleHonestKeys honest) Raw)
  · rw [liftComp_eq_liftM]
    exact isQueryBoundP_liftM_isRight _
  · intro keys _
    unfold trial
    apply isQueryBoundP_bind (run_challengerShaBudget keys _ _ h s (shaBound _) (signBound _))
    rintro ⟨_ | claim, logs⟩ _
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
        (fun _ _ => isQueryBoundP_pure _ _ 0)

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
