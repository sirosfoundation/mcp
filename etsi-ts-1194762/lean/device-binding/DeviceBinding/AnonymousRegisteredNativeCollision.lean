-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredOriginalMarginal
import DeviceBinding.AnonymousCollisionReplay
import DeviceBinding.AnonymousSigningHistory

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec ENNReal SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding
open Signing.ReplayAuxiliary (baseCost embed resolve_embed)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {honest : Nat} {A B : Type}

private theorem fixedNative_wallet (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Ports honest) A) (logs : Logs honest) :
    fixedRun sha keys P logs =
      fixedPublic sha (fun _ => 0) (runWallet keys (simulateQ walletPort P) logs) := by
  rw [runWallet_eq_native]
  simp only [fixedPublic, fixedMixedShake, resolve_embed, fixedRun]

theorem fixedNative_fromSnapshot (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Ports honest) A) (snapshot : Logs honest) :
    fixedRun sha keys P snapshot =
      (fun z => (z.1,snapshot.append z.2)) <$> fixedRun sha keys P (fun _ => []) := by
  rw [fixedNative_wallet, fixedNative_wallet sha keys P (fun _ => []), runWallet_fromSnapshot]
  simp only [fixedPublic, fixedMixedShake, simulateQ_map]
  rfl

theorem fixedNative_replayCollision (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (target : Signing.LateTarget P256Point ByteArray) (P : OracleComp (Ports honest) A) (s : Nat)
    (budget : IsQueryBoundP P (fun q => nativeSignCost q = true) s) :
    Pr{let z ← fixedRun sha keys P (fun _ => [])}[
      AnyReplayPoint keys (InnerDigestSigning.p256Representative ∘ sha) target z.2] ≤
      s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  rw [fixedNative_wallet]
  apply runWallet_fixed_collision
  · apply budget.simulateQ_of_step
    · rintro ((n | req) | k) h
      · cases h
      · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
      · cases h
    · rintro ((n | req) | k) h
      · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [baseCost])
      · exact (h rfl).elim
      · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [baseCost])
  · simp [AnyReplayPoint, Signing.PointSeen]

private theorem fixedNative_map (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Ports honest) A) (f : A → B) (logs : Logs honest) :
    fixedRun sha keys (f <$> P) logs = (fun z => (f z.1,z.2)) <$> fixedRun sha keys P logs := by
  simp only [fixedRun, run, simulateQ_map, StateT.run_map]

private theorem fixedNative_bindCompiled (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Requests honest) A) (next : A → OracleComp (Requests honest) B)
    (c : Cache honest) (logs : Logs honest) :
    fixedRun sha keys (compiled (P >>= next) c) logs = (fixedRun sha keys (compiled P c) logs >>= fun z =>
      fixedRun sha keys (compiled (next z.1.1) z.1.2) z.2) := by
  simp only [compiled, simulateQ_bind, StateT.run_bind, fixedBind]

private theorem fixedNative_coins (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : ProbComp A) (logs : Logs honest) :
    fixedRun sha keys (liftComp P (Ports honest)) logs = (fun a => (a,logs)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [liftComp_bind, fixedBind, liftComp_query]
    change (fixedRun sha keys ((Ports honest).query (.inl (.inl q))) logs >>= _) = _
    rw [fixedCoin]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply] at ih ⊢
    exact bind_congr ih

private noncomputable def fixedBaseWallet (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) A) (shake : LocalShakeCache) (logs : Logs honest) :=
  fixedRun sha keys (simulateQ (translatePort (replayAddress 0)) (localRun P shake)) logs

private theorem fixedBaseWallet_bind (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) A) (next : A → OracleComp (WalletClient honest) B)
    (shake : LocalShakeCache) (logs : Logs honest) :
    fixedBaseWallet sha keys (P >>= next) shake logs = (fixedBaseWallet sha keys P shake logs >>= fun z =>
      fixedBaseWallet sha keys (next z.1.1) z.1.2 z.2) := by
  simp only [fixedBaseWallet,localRun,simulateQ_bind,StateT.run_bind,fixedBind]

private theorem fixedBaseWallet_sha (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (m : ByteArray) (shake : LocalShakeCache) (logs : Logs honest) :
    fixedBaseWallet sha keys ((WalletClient honest).query (.inr (.inl (.inl m)))) shake logs =
      pure ((sha (replayAddress 0 m),shake),logs) := by
  simp only [fixedBaseWallet, localRun, simulateQ_spec_query, localStep, StateT.run_lift, simulateQ_bind,
    translatePort, simulateQ_pure, fixedBind, fixedPure]
  change ((fixedRun sha keys ((Ports honest).query (.inr (replayAddress 0 m))) logs) >>= _) = _
  rw [readSHA, pure_bind]

private def acceptanceDigest {G1 : Type} {L limbs : Nat} (sha : ByteArray → BindingDigest)
    (observation : Search.Observation G1 L limbs) : Prop :=
  ∀ a, observation.accepted = some a → a.digest = sha (replayAddress 0 a.view.target.message)

private theorem baseObservation_digest {PK Nonce G1 : Type} {L limbs : Nat}
    (read : Mode1Reader PK Nonce G1 L limbs) (p : Profile) (pk : PK) (n : Nonce) (wire : ByteArray)
    (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (shake : LocalShakeCache) (logs : Logs honest)
    {z : (Search.Observation G1 L limbs × LocalShakeCache) × Logs honest}
    (seen : z ∈ support (fixedBaseWallet sha keys
      (simulateQ Search.verifierPort (Search.observationRead read p pk n wire)) shake logs)) :
    acceptanceDigest sha z.1.1 := by
  simp only [Search.observationRead, simulateQ_bind, fixedBaseWallet_bind, mem_support_bind_iff] at seen
  obtain ⟨⟨⟨view,cache⟩,history⟩,_,after⟩ := seen
  cases view with
  | none =>
    simp only [simulateQ_pure, fixedBaseWallet, localRun, StateT.run_pure, fixedPure,
      support_pure, Set.mem_singleton_iff] at after
    subst z
    simp [acceptanceDigest]
  | some view =>
    change z ∈ support (fixedBaseWallet sha keys
      (((WalletClient honest).query (.inr (.inl (.inl view.target.message))) : OracleComp (WalletClient honest) _) >>=
        fun digest => pure ⟨wire,some ⟨view,digest⟩⟩) cache history) at after
    rw [fixedBaseWallet_bind, fixedBaseWallet_sha, pure_bind] at after
    simp only [fixedBaseWallet, localRun, simulateQ_pure, StateT.run_pure, fixedPure, support_pure,
      Set.mem_singleton_iff] at after
    subst z
    intro acc eq
    cases eq
    rfl

variable {honest controlled limbs N L width : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L width limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray) (encode : Nonce → ByteArray)

local notation "Evidence" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "Row" => LayoutRow base × WalletLog honest

omit [SampleableType Nonce] in
private theorem nativeRow_digest (p : Profile) (pk : I.PK) (n : ByteArray)
    (P : OracleComp (WalletClient honest) ByteArray) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (shake : LocalShakeCache) (history : Logs honest)
    {z : (LayoutRow base × LocalShakeCache) × Logs honest}
    (seen : z ∈ support (fixedBaseWallet sha keys (registeredRow base I v parsed req full p pk n P) shake history)) :
    acceptanceDigest sha z.1.1.original := by
  simp only [registeredRow, fixedBaseWallet_bind, mem_support_bind_iff] at seen
  obtain ⟨⟨⟨wire,_⟩,_⟩,_,⟨⟨⟨observation,_⟩,_⟩,hObservation,⟨⟨⟨checked,_⟩,_⟩,_,after⟩⟩⟩ := seen
  have digest := baseObservation_digest _ _ _ _ _ _ _ _ _ hObservation
  cases checked with
  | none =>
    simp only [fixedBaseWallet, localRun, simulateQ_pure, StateT.run_pure, fixedPure, support_pure,
      Set.mem_singleton_iff] at after
    subst z
    exact digest
  | some obs =>
    rw [fixedBaseWallet_bind, mem_support_bind_iff] at after
    obtain ⟨_,_,h⟩ := after
    simp only [fixedBaseWallet, localRun, simulateQ_pure, StateT.run_pure, fixedPure, support_pure,
      Set.mem_singleton_iff] at h
    subst z
    exact digest

omit [SampleableType Nonce] in
private theorem firstRegisteredRow_digest (p : Profile) (pk : I.PK) (n : ByteArray)
    (P : OracleComp (WalletClient honest) ByteArray) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (shake : LocalShakeCache) (history : Logs honest)
    {z : (((Row × fixedTape.World × LocalShakeCache) × Cache honest) × Logs honest)}
    (seen : z ∈ support (fixedRun sha keys (compiled (walletPass (replayAddress 0)
      (registeredRow base I v parsed req full p pk n P) fixedTape.empty shake) (fun _ => none)) history)) :
    acceptanceDigest sha z.1.1.1.1.original := by
  have inside : ((z.1.1.1.1,z.1.1.2.2),z.2) ∈ support (fixedBaseWallet sha keys
      (registeredRow base I v parsed req full p pk n P) shake history) := by
    unfold fixedBaseWallet
    rw [← walletPass_original]
    rw [support_map]
    exact ⟨z,seen,rfl⟩
  exact nativeRow_digest base I v parsed req full p pk n P sha keys shake history inside

def replayPassCount (p : Profile) (limbs S T U V : Nat) := passCount p limbs S T U V - 1

omit [SampleableType Nonce] in
noncomputable def registeredReplaySuffix (p : Profile) (pk : I.PK) (n : ByteArray)
    (P : OracleComp (WalletClient honest) ByteArray) (S T U V : Nat) (words : Fin S → Prefix128)
    (row : Row) (tape : fixedTape.World) (shake : LocalShakeCache) :=
  allPasses base.transfer.reps (registeredRow base I v parsed req full p pk n P)
    (fun j rows => phase (limbs := limbs) words
      (selectOriginal (limbs := limbs) (rowCenter base (honest := honest)) p S T U V j rows))
    (replayPassCount p limbs S T U V) 1 [row] tape shake

omit [SampleableType Nonce] in
private theorem registeredRows_split (p : Profile) (pk : I.PK) (n : ByteArray)
    (P : OracleComp (WalletClient honest) ByteArray) (S T U V : Nat) (words : Fin S → Prefix128)
    (shake : LocalShakeCache) :
    registeredRows base I v parsed req full p pk n P S T U V words shake =
      (walletPass (replayAddress 0) (registeredRow base I v parsed req full p pk n P) fixedTape.empty shake >>=
        fun (row,tape,cache) => registeredReplaySuffix base I v parsed req full p pk n P S T U V words row tape cache) := by
  have count : passCount p limbs S T U V = Nat.succ (replayPassCount p limbs S T U V) := by
    simp [passCount, replayPassCount, Nat.add_comm]
  unfold registeredRows
  rw [count]
  simp only [allPasses]
  rfl

/-- Splitting the registered schedule after its first pass preserves the
physical SHA and signing state passed to every later replay. -/
theorem registeredRows_fixedSplit (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (p : Profile) (pk : I.PK) (n : ByteArray)
    (P : OracleComp (WalletClient honest) ByteArray) (S T U V : Nat)
    (words : Fin S → Prefix128) (shake : LocalShakeCache)
    (memo : Cache honest) (logs : Logs honest) :
    fixedRun sha keys
      (compiled (registeredRows base I v parsed req full p pk n P S T U V words shake) memo) logs =
    (fixedRun sha keys
      (compiled (walletPass (replayAddress 0)
        (registeredRow base I v parsed req full p pk n P) fixedTape.empty shake) memo) logs >>= fun z =>
      fixedRun sha keys (compiled (registeredReplaySuffix base I v parsed req full p pk n P S T U V words
        z.1.1.1 z.1.1.2.1 z.1.1.2.2) z.1.2) z.2) := by
  rw [registeredRows_split base I v parsed req full p pk n P S T U V words shake]
  exact fixedNative_bindCompiled sha keys _ _ memo logs

def RegisteredHistory (E : Type) (honest : Nat) := (Option E × Logs honest) × Logs honest

/-- Run the actual registered client, retaining the physical snapshot from
the original pass and the successful physical signatures made after it.
The forwarding memo, wallet tape and both public caches remain shared. -/
noncomputable def registeredReplaySplit (p : Profile) (S T U V : Nat)
    (keys : Fin honest → EnrollmentSecret) : OracleComp Raw (RegisteredHistory Evidence honest) := do
  let (ctx,_) ← run keys (simulateQ (translatePort (replayAddress 0)) (localRun
    (registeredSetup (Nonce := Nonce) I schema choose pre (honestPublicKey ∘ keys)) (fun _ => none))) (fun _ => [])
  match ctx with
  | (none,_) => pure ((none,fun _ => []),fun _ => [])
  | (some (st,n,reads),shake) => do
    let words ← liftComp ($ᵗ (Fin S → Prefix128)) Raw
    let (((row,tape,cache),memo),before) ← run keys
      (compiled (walletPass (replayAddress 0) (registeredRow base I v parsed req full p st.issuerKey
        (encode n) (wallet st.walletState n)) fixedTape.empty shake) (fun _ => none)) (fun _ => [])
    let (after,suffix) ← run keys
      (compiled (registeredReplaySuffix base I v parsed req full p st.issuerKey (encode n)
        (wallet st.walletState n) S T U V words row tape cache) memo) (fun _ => [])
    pure ((registeredEvidence base I schema p st n reads after.1.1,before),suffix)

private def finishHistory (h : RegisteredHistory A honest) : Option A × Logs honest :=
  (h.1.1,h.1.2.append h.2)

private theorem nativeFixed_reached (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Ports honest) A) (logs : Logs honest) {out : A × Logs honest}
    (seen : out ∈ support (fixedRun sha keys P logs)) : out.1 ∈ support P := by
  induction P using OracleComp.inductionOn generalizing logs with
  | pure _ =>
    rw [fixedPure, support_pure, Set.mem_singleton_iff] at seen
    simp [seen]
  | query_bind q cont ih =>
    rw [fixedBind, mem_support_bind_iff] at seen
    obtain ⟨step,_,later⟩ := seen
    rw [mem_support_bind_iff]
    exact ⟨step.1,by simp,ih step.1 step.2 later⟩

private theorem retainedAfterOriginal {D : Type} {limbs : Nat} (reps : Nat)
    (P : OracleComp (WalletClient honest) D) (pick : Nat → List (D × WalletLog honest) → ReplayPass limbs)
    (T j : Nat) (first : D × WalletLog honest) (previous : List (D × WalletLog honest))
    (tape : fixedTape.World) (shake : LocalShakeCache)
    {out : List (D × WalletLog honest) × fixedTape.World × LocalShakeCache}
    (seen : out ∈ support (allPasses reps P pick T j (previous ++ [first]) tape shake)) :
    out.1.getLast? = some first := by
  induction T generalizing j previous tape shake with
  | zero =>
    simp only [allPasses,support_pure,Set.mem_singleton_iff] at seen
    simp [seen]
  | succ k ih =>
    simp only [allPasses,mem_support_bind_iff] at seen
    obtain ⟨route,_,⟨row,tape',shake'⟩,_,after⟩ := seen
    exact ih _ (row::previous) tape' shake' after

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
