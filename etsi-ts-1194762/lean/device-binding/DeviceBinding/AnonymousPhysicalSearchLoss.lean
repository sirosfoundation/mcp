-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchAllSites
import DeviceBinding.AnonymousPhysicalRegisteredMixture

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open MultiUser MultiUser.DigestSigning
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {L limbs N S T U V honest : Nat}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "Row" => LayoutRow base × WalletLog honest
variable (p : Profile) (fits : base.transfer.bc ≤ 256) (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)

-- Observable search failure in the returned rows at a checked accepted center.
def rowsSearchMiss (rows : List Row) (S T U V : Nat) : Prop :=
  ∃ (org : Row) (c : Center) (a : Obs), rows.getLast? = some org ∧ rowCenter base org = some c ∧
    org.1.parsed = some a ∧ check a = true ∧
    ((∀ z, pickRegistered base p fits check S T U V rows = some z → z.shake = none) ∨
     (∀ z, pickRegistered base p fits check S T U V rows = some z → z.auxMiss))

-- A prior challenge or a collision between distinct B0 inputs.
def rowsSearchExceptional (prior : BindingDigest → Option Prefix128) (cache : SharedShaXmd.Cache)
    (H : ByteArray → BindingDigest) (rows : List Row) (S T U V : Nat) : Prop :=
  ∃ (org : Row) (c : Center) (a : Obs), rows.getLast? = some org ∧ rowCenter base org = some c ∧
    org.1.parsed = some a ∧ check a = true ∧
    (prior c.binding ≠ none ∨
     (∃ (j : Fin limbs) (t : Fin base.transfer.reps), cache (transferAddress c.binding j t) ≠ none) ∨
     (∃ r : Option (PARoles p), let k := r.map (scheduledRound p)
       cache (firstAddress H (roleInput k c.binding) (roleDST k)) ≠ none) ∨
     cache (blockKey c.bbsSeed.val 1 bbsTag) ≠ none ∨ rowsFieldCollision base p H c a rows S T U V)

theorem rowsSearchMiss_split (prior : BindingDigest → Option Prefix128) (cache : SharedShaXmd.Cache)
    (H : ByteArray → BindingDigest) (rows : List Row) (miss : rowsSearchMiss base p fits check rows S T U V) :
    (rowsShakeLoss base p fits check prior rows S T U V ∨ rowsAuxLoss base fits check p cache H rows S T U V) ∨
    rowsSearchExceptional base p check prior cache H rows S T U V := by
  obtain ⟨org,c,a,h1,h2,h3,h4,bad⟩ := miss
  by_cases exc : rowsSearchExceptional base p check prior cache H rows S T U V
  · exact Or.inr exc
  left
  have clear := fun x => exc ⟨org,c,a,h1,h2,h3,h4,x⟩
  rcases bad with shake | aux
  · exact Or.inl ⟨org,c,a,h1,h2,h3,h4,Classical.byContradiction (fun h => clear (Or.inl h)),shake⟩
  · exact Or.inr ⟨org,c,a,h1,h2,h3,h4,
      fun j t => Classical.byContradiction (fun h => clear (.inr (.inl ⟨j,t,h⟩))),
      fun r => Classical.byContradiction (fun h => clear (.inr (.inr (.inl ⟨r,h⟩)))),
      Classical.byContradiction (fun h => clear (.inr (.inr (.inr (.inl h))))),
      fun h => clear (.inr (.inr (.inr (.inr h)))),aux⟩

variable (pk : I.PK) (nonce : ByteArray) (reads : List PrefixHashRead)

/-- The extra table is retained in the analysis to measure pins and collisions. -/
noncomputable def annotatedRows (ks : Finset ByteArray) (keys : Fin honest → EnrollmentSecret)
    (client : OracleComp (WalletClient honest) ByteArray) (shake : LocalShakeCache) (logs : Logs honest)
    (S T U V : Nat) : ProbComp ((ByteArray → BindingDigest) × List Row) := do
  let ext ← $ᵗ (↥ks → BindingDigest)
  let cache := fun k => PrefixHashRead.shaAt k reads
  let outside := fun k => if h : k ∈ ks then ext ⟨k,h⟩ else 0
  let z ← (do
    let x ← samplePartnerCoins limbs base.transfer.reps T U V
    let ws ← $ᵗ (Fin S → Prefix128)
    let H := partnerSHA cache outside x
    Prod.mk x <$> ((fun z => z.1.1.1) <$> MultiUser.DigestSigning.fixedRun H keys (compiled
      (registeredRows base I v parsed req source p pk nonce client S T U V ws shake) (fun _ => none)) logs))
  pure (fillSHA cache (originalPartnerTable cache outside z.1),z.2)

variable (keys : Fin honest → EnrollmentSecret) (client : OracleComp (WalletClient honest) ByteArray)
variable (shake : LocalShakeCache) (logs : Logs honest)

/-- The eligible SHAKE and SHA failures are measured in the same execution;
the exterior of the single physical SHA table is sampled before either search. -/
theorem annotatedRows_eligible (ks : Finset ByteArray) (qWallet qRead qShake ht hx hb hs : Nat)
    (hw : ∀ sh, IsQueryBoundP (simulateQ (nativeAt sh) client) (fun t => signedSeedCost t = true) qWallet)
    (hr : ∀ wire, IsQueryBoundP (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)
      (fun t => Sum.isLeft t = true) qRead)
    (hshake : IsQueryBoundP (registeredRow base I v parsed req source p pk nonce client) asksShake qShake)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← annotatedRows base I v parsed req source p pk nonce reads ks keys client shake logs S T U V}[
      rowsShakeLoss base p fits check (shake ∘ ShakeProjection.address) z.2 S T U V ∨
      rowsAuxLoss base fits check p (fun k => PrefixHashRead.shaAt k reads) z.1 z.2 S T U V ] ≤
      ((((qShake+1) * (1+hs) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) + searchTail (Fintype.card Prefix128) hs S) +
      (deviceSearchAllowance limbs base.transfer.reps base.transfer.bc (qWallet+qRead) (Fintype.card (PARoles p)) ht hx T U +
        bbsAllowance (qWallet+qRead) hb V) := by
  unfold annotatedRows
  apply prEvent_bind_le_of_forall_le
  intro ext
  rw [← map_eq_pure_bind,prEvent_map]
  exact registeredRun_allMiss base I v parsed req source p pk nonce reads fits
    (fun k => if h : k ∈ ks then ext ⟨k,h⟩ else 0) check keys client shake (fun _ => logs)
    qWallet qRead qShake ht hx hb hs hw hr hshake fitI

/-- Erasing the analytical table gives the actual row list of the ordinary
public-hash client, including rejected returns. -/
theorem annotatedRows_physical (initial : SharedShaXmd.Cache)
    (fresh : ∀ i : PoolIndex base.transfer.reps T U V, initial (poolByte i) = none)
    (agree : ∀ k, initial (replayAddress 0 k) = PrefixHashRead.shaAt k reads)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    ∃ ks : Finset ByteArray, (Prod.snd <$> annotatedRows base I v parsed req source p pk nonce reads ks
      keys client shake logs S T U V) =ᵈ Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredRawRows base I v parsed req source keys p pk nonce client S T U V shake logs) initial := by
  obtain ⟨ks,law⟩ := registeredRawRows_mixture base I v parsed req source keys p pk nonce client shake logs initial
    (fun k => PrefixHashRead.shaAt k reads) fresh agree fitI
  refine ⟨ks, ?_⟩
  apply EvalDistEq.trans _ law
  unfold annotatedRows
  simp only [map_bind, bind_pure_comp, Functor.map_map]
  exact EvalDistEq.rfl

/-- Unconditional miss probability for the returned physical rows. The
remaining exceptional event is exactly an earlier selected read or a field
B0 collision on the retained original. -/
theorem physicalRows_miss (initial : SharedShaXmd.Cache)
    (fresh : ∀ i : PoolIndex base.transfer.reps T U V, initial (poolByte i) = none)
    (agree : ∀ k, initial (replayAddress 0 k) = PrefixHashRead.shaAt k reads) (qWallet qRead qShake ht hx hb hs : Nat)
    (hw : ∀ sh, IsQueryBoundP (simulateQ (nativeAt sh) client) (fun t => signedSeedCost t = true) qWallet)
    (hr : ∀ wire, IsQueryBoundP (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)
      (fun t => Sum.isLeft t = true) qRead)
    (hshake : IsQueryBoundP (registeredRow base I v parsed req source p pk nonce client) asksShake qShake)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    ∃ ks : Finset ByteArray,
      Pr{let rows ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredRawRows base I v parsed req source keys p pk nonce client S T U V shake logs) initial)}[
          rowsSearchMiss base p fits check rows S T U V] ≤
      (((((qShake+1) * (1+hs) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) + searchTail (Fintype.card Prefix128) hs S) +
       (deviceSearchAllowance limbs base.transfer.reps base.transfer.bc (qWallet+qRead) (Fintype.card (PARoles p)) ht hx T U +
        bbsAllowance (qWallet+qRead) hb V)) +
       Pr{let z ← annotatedRows base I v parsed req source p pk nonce reads ks keys client shake logs S T U V}[
         rowsSearchExceptional base p check (shake ∘ ShakeProjection.address)
           (fun k => PrefixHashRead.shaAt k reads) z.1 z.2 S T U V] := by
  obtain ⟨ks,law⟩ := annotatedRows_physical base I v parsed req source p pk nonce reads keys client shake logs
    initial fresh agree fitI
  refine ⟨ks, ?_⟩
  rw [← law.prEvent_eq,prEvent_map]
  let P := annotatedRows base I v parsed req source p pk nonce reads ks keys client shake logs S T U V
  let cache := fun k => PrefixHashRead.shaAt k reads
  let ok := fun z : (ByteArray → BindingDigest) × List Row =>
    rowsShakeLoss base p fits check (shake ∘ ShakeProjection.address) z.2 S T U V ∨
    rowsAuxLoss base fits check p cache z.1 z.2 S T U V
  let exc := fun z : (ByteArray → BindingDigest) × List Row =>
    rowsSearchExceptional base p check (shake ∘ ShakeProjection.address) cache z.1 z.2 S T U V
  refine (prEvent_mono_of_support P _ (fun z => ok z ∨ exc z) ?_).trans
    ((prEvent_or_le P ok exc).trans (add_le_add ?_ le_rfl))
  · intro z _ h
    exact rowsSearchMiss_split base p fits check _ _ _ _ h
  · exact annotatedRows_eligible base I v parsed req source p fits check pk nonce reads keys client shake logs ks
      qWallet qRead qShake ht hx hb hs hw hr hshake fitI

end DeviceBinding.AnonymousEnrollment.Search
