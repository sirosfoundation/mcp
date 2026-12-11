-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetNativeBridge
import DeviceBinding.AnonymousPrefixBudgetWalletCost
import DeviceBinding.AnonymousRegisteredPrefixCache
import DeviceBinding.AnonymousPhysicalRegisteredMixture
import DeviceBinding.AnonymousSearchTransport
import DeviceBinding.AnonymousRegisteredFirstPassLaw

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open Signing.ReplayAuxiliary
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

private theorem scheduledRound_mem_fieldRounds (p : Profile) (r : Option (PARoles p)) :
    r.map (scheduledRound p) ∈ fieldRounds p := by
  cases p with
  | sharedBit =>
    cases r with
    | none => simp [fieldRounds]
    | some j => exact nomatch j
  | separatePA =>
    cases r with
    | none => simp [fieldRounds]
    | some j =>
      simp [fieldRounds,scheduledRound]
      exact ⟨_,rfl⟩

/-- The prior-address part of the native registered loss at the original
center, expressed with the actual base-table answers. -/
def RegisteredPriorAddressPin (p : Profile) (limbs reps : Nat)
    (table : ByteArray → BindingDigest) (reads : List PrefixHashRead) (c : Center) : Prop :=
  PrefixHashRead.shakeRootAt reads c.binding ≠ none ∨
    (∃ (j : Fin limbs) (t : Fin reps), PrefixHashRead.shaAt (transferAddress c.binding j t) reads ≠ none) ∨
    (∃ r : Option (PARoles p), let k := r.map (scheduledRound p)
      PrefixHashRead.shaAt (firstAddress table (roleInput k c.binding) (roleDST k)) reads ≠ none) ∨
    PrefixHashRead.bbsFirstAt reads c.bbsSeed ≠ none

private theorem some_of_ne_none {A : Type} {x : Option A} (h : x ≠ none) : ∃ a, x = some a := by
  cases x <;> simp_all

/-- Each physical prior-address branch is scored by the common original's
existing joint pin predicate once its explicitly recorded field seeds
agree with the original SHA table. -/
theorem registeredPriorAddressPin_to_logged (p : Profile) (limbs reps : Nat)
    (table : ByteArray → BindingDigest) (before after : List PrefixHashRead) (c : Center)
    (seedReads : ∀ role ∈ fieldRounds p, let msg := b0Key (roleInput role c.binding) (roleDST role)
      PrefixHashRead.shaAt msg after = some (table msg))
    (pinned : RegisteredPriorAddressPin p limbs reps table before c) :
    AnyRegisteredPrefixPin limbs reps (fieldRounds p) c.binding c.bbsSeed before after := by
  rcases pinned with shake | ⟨j,t,transfer⟩ | ⟨r,field⟩ | bbs
  · exact Or.inl (Or.inl (some_of_ne_none shake))
  · obtain ⟨word,known⟩ := some_of_ne_none transfer
    exact Or.inl (Or.inr (Or.inl ⟨j,t,word,known⟩))
  · let role := r.map (scheduledRound p)
    have mem : role ∈ fieldRounds p := scheduledRound_mem_fieldRounds p r
    obtain ⟨word,known⟩ := some_of_ne_none field
    exact Or.inl (Or.inr (Or.inr ⟨role,mem,_,word,seedReads role mem,known⟩))
  · exact Or.inr (some_of_ne_none bbs)

variable {honest controlled limbs N L : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled

/-- Run the common original with the exact registered pre-nonce setup,
ordinary byte-signing wallet, and recorded field seed reads for every
scheduled role. The old cache log is kept after registration abort. -/
noncomputable def registeredPriorPinTrace (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (tail : ByteArray → Option DeviceBindingTailBytes) :=
  recordPrefixAndRun (publicPrefix I schema choose pre (honestPublicKey ∘ keys))
    (independentNonceSuffix (registeredAllPinPass base encode
      (fun (ctx : Ctx) n => Prod.fst <$> runWallet keys (wallet ctx.walletState n) logs)
      p PublicPrefix.issuerKey req full tail (fieldRounds p)))

theorem fieldRounds_count (p : Profile) : (fieldRounds p).length = fieldRoleCount p := by
  cases p <;> simp [fieldRounds, fieldRoleCount]

/-- Joint probability cost for all four prior-address cases, using the
actual registered prefix and executed frozen wallet caps. -/
theorem registeredPriorPinTrace_le (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (tail : ByteArray → Option DeviceBindingTailBytes)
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
    Pr{let z ← runMixedPublic (registeredPriorPinTrace base I schema choose pre wallet encode req full keys logs p tail)
        (fun _ => none)}[
      ∃ n root seed, z.2.1 = some (n,some (root,seed)) ∧
        AnyRegisteredPrefixPin limbs base.transfer.reps (fieldRounds p) root seed z.2.2.1 z.2.2.2] ≤
      (qPre : ℝ≥0∞) * ν + ((qPre : ℝ≥0∞) * ν + (qOriginal : ℝ≥0∞) *
        (((9 * qPre : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
  intro qPre qOriginal
  have bound := registeredAllPinPass_pin_le base encode encodeInj
    (publicPrefix I schema choose pre (honestPublicKey ∘ keys))
    (fun (ctx : Ctx) n => Prod.fst <$> runWallet keys (wallet ctx.walletState n) logs)
    p PublicPrefix.issuerKey req full sameNonce pairing bp2 tail (fieldRounds p) fits qPre (3*h+s) r
    (publicPrefix_budget I schema choose pre _ qKeys qIssue keyBound issueBound)
    (fun ctx n => by
      rw [isQueryBoundP_map_iff]
      exact runWallet_hashBudget keys (wallet ctx.walletState n) h s
        (walletBound ctx.walletState n) (signBound ctx.walletState n) logs)
    sourceBound ν point
  simpa only [registeredPriorPinTrace, fieldRounds_count, qOriginal] using bound

variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)

/-- Later scheduled passes cannot change any score computed from the oldest
row and the same fixed physical SHA table. In particular this applies to
the prior-address score with its actual original seed lookup. -/
theorem registeredRawRows_oldest_marginal {C : Type} (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (pk : I.PK) (nonce : ByteArray) (client : OracleComp (WalletClient honest) ByteArray)
    (S T U V : Nat) (shake : LocalShakeCache) (logs : Logs honest) (sha : ByteArray → BindingDigest)
    (project : Option (LayoutRow base × WalletLog honest) → C) :
    (fun rows => project rows.getLast?) <$>
        simulateQ (Signing.Table.fixed sha)
          (registeredRawRows base I v parsed req full keys p pk nonce client S T U V shake logs) =ᵈ
      (fun z => project (some z.1.1.1)) <$>
        MultiUser.DigestSigning.fixedRun sha keys (compiled
          (walletPass (replayAddress 0) (registeredRow base I v parsed req full p pk nonce client)
            Rewinding.fixedTape.empty shake) (fun _ => none)) logs := by
  simp only [registeredRawRows, simulateQ_bind, Signing.simulateQ_fixed_liftCoins, simulateQ_map,
    map_bind, Functor.map_map]
  refine (_root_.EvalDistEq.bind_right _ (fun words => ?_)).trans (OracleComp.EvalDistEq.bind_const _ _)
  unfold registeredRows passCount
  rw [Nat.one_add]
  simpa only [MultiUser.DigestSigning.fixedRun, Function.comp_def] using
    allPasses_first_law sha keys _ _ _ rfl _ shake logs project

end DeviceBinding.AnonymousEnrollment.Search
