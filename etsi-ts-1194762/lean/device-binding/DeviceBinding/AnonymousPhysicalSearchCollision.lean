-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalSearchLoss
import DeviceBinding.AnonymousRegisteredB0Collision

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


variable (pk : I.PK) (nonce : ByteArray) (reads : List PrefixHashRead)
variable (keys : Fin honest → EnrollmentSecret) (client : OracleComp (WalletClient honest) ByteArray)
variable (shake : LocalShakeCache) (logs : Logs honest)

/-- The chosen finite support covers the search and actual collision check
jointly. This avoids combining probabilities from two different exteriors. -/
theorem annotatedRows_withCollision (initial : SharedShaXmd.Cache)
    (fresh : ∀ i : PoolIndex base.transfer.reps T U V, initial (poolByte i) = none)
    (agree : ∀ k, initial (replayAddress 0 k) = PrefixHashRead.shaAt k reads)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    ∃ ks : Finset ByteArray,
      ((fun z => (z.2,fieldB0Hit z.1 (registeredFieldB0Pairs base p S T U V z.2))) <$>
       annotatedRows base I v parsed req source p pk nonce reads ks keys client shake logs S T U V) =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report base (registeredRawRows base I v parsed req source keys p pk nonce client
          S T U V shake logs) id p S T U V) initial := by
  obtain ⟨ks,law⟩ := registeredRawRows_fieldB0_mixture base I v parsed req source keys p pk nonce client shake logs
    initial (fun k => PrefixHashRead.shaAt k reads) fresh agree fitI
  refine ⟨ks, ?_⟩
  apply EvalDistEq.trans _ law
  unfold annotatedRows
  simp only [map_bind, bind_pure_comp, Functor.map_map]
  exact EvalDistEq.rfl

/-- One of the registered selected addresses was read before the nonce. -/
def rowsSearchPrior (prior : BindingDigest → Option Prefix128) (cache : SharedShaXmd.Cache)
    (H : ByteArray → BindingDigest) (rows : List Row) : Prop :=
  ∃ (org : Row) (c : Center) (a : Obs), rows.getLast? = some org ∧ rowCenter base org = some c ∧
    org.1.parsed = some a ∧ check a = true ∧
    (prior c.binding ≠ none ∨
     (∃ (j : Fin limbs) (t : Fin base.transfer.reps), cache (transferAddress c.binding j t) ≠ none) ∨
     (∃ r : Option (PARoles p), let k := r.map (scheduledRound p)
       cache (firstAddress H (roleInput k c.binding) (roleDST k)) ≠ none) ∨
     cache (blockKey c.bbsSeed.val 1 bbsTag) ≠ none )

theorem exception_prior_or_field (prior : BindingDigest → Option Prefix128) (cache : SharedShaXmd.Cache)
    (H : ByteArray → BindingDigest) (rows : List Row)
    (hit : rowsSearchExceptional base p check prior cache H rows S T U V) :
    rowsSearchPrior base p check prior cache H rows ∨
    fieldB0Hit H (registeredFieldB0Pairs base p S T U V rows) = true := by
  obtain ⟨org,c,a,h1,h2,h3,h4,bad⟩ := hit
  rcases bad with h | h | h | h | h
  · exact Or.inl ⟨org,c,a,h1,h2,h3,h4,Or.inl h⟩
  · exact Or.inl ⟨org,c,a,h1,h2,h3,h4,.inr (.inl h)⟩
  · exact Or.inl ⟨org,c,a,h1,h2,h3,h4,.inr (.inr (.inl h))⟩
  · exact Or.inl ⟨org,c,a,h1,h2,h3,h4,.inr (.inr (.inr h))⟩
  · exact Or.inr (rowsFieldCollision_detected base H p S T U V rows org c a h1 h2 h3 h)

/-- The ordinary tagged experiment pays the registered prior reads and its own collision report event. -/
theorem physicalRows_fieldReport_miss (initial : SharedShaXmd.Cache)
    (fresh : ∀ i : PoolIndex base.transfer.reps T U V, initial (poolByte i) = none)
    (agree : ∀ k, initial (replayAddress 0 k) = PrefixHashRead.shaAt k reads) (qWallet qRead qShake ht hx hb hs : Nat)
    (hw : ∀ sh, IsQueryBoundP (simulateQ (nativeAt sh) client) (fun t => signedSeedCost t = true) qWallet)
    (hr : ∀ wire, IsQueryBoundP (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)
      (fun t => Sum.isLeft t = true) qRead)
    (hshake : IsQueryBoundP (registeredRow base I v parsed req source p pk nonce client) asksShake qShake)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    ∃ ks : Finset ByteArray,
      Pr{let z ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report base (registeredRawRows base I v parsed req source keys p pk nonce client S T U V shake logs) id p S T U V) initial)}[
          rowsSearchMiss base p fits check z.1 S T U V] ≤
      (((((qShake+1) * (1+hs) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) + searchTail (Fintype.card Prefix128) hs S) +
       (deviceSearchAllowance limbs base.transfer.reps base.transfer.bc (qWallet+qRead) (Fintype.card (PARoles p)) ht hx T U +
        bbsAllowance (qWallet+qRead) hb V)) +
       Pr{let z ← annotatedRows base I v parsed req source p pk nonce reads ks keys client shake logs S T U V}[
         rowsSearchPrior base p check (shake ∘ ShakeProjection.address)
           (fun k => PrefixHashRead.shaAt k reads) z.1 z.2] +
       Pr{let z ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report base (registeredRawRows base I v parsed req source keys p pk nonce client S T U V shake logs) id p S T U V) initial)}[z.2 = true] := by
  obtain ⟨ks,law⟩ := annotatedRows_withCollision base I v parsed req source p pk nonce reads keys client shake logs
    initial fresh agree fitI
  refine ⟨ks, ?_⟩
  rw [← law.prEvent_eq,prEvent_map,← law.prEvent_eq (fun z => z.2 = true),prEvent_map]
  let P := annotatedRows base I v parsed req source p pk nonce reads ks keys client shake logs S T U V
  let cache := fun k => PrefixHashRead.shaAt k reads
  let ok := fun z : (ByteArray → BindingDigest) × List Row =>
    rowsShakeLoss base p fits check (shake ∘ ShakeProjection.address) z.2 S T U V ∨
    rowsAuxLoss base fits check p cache z.1 z.2 S T U V
  let prior := fun z : (ByteArray → BindingDigest) × List Row =>
    rowsSearchPrior base p check (shake ∘ ShakeProjection.address) cache z.1 z.2
  let field := fun z : (ByteArray → BindingDigest) × List Row =>
    fieldB0Hit z.1 (registeredFieldB0Pairs base p S T U V z.2) = true
  refine (prEvent_mono_of_support P _ (fun z => (ok z ∨ prior z) ∨ field z) ?_).trans
    ((prEvent_or_le P (fun z => ok z ∨ prior z) field).trans (add_le_add ?_ le_rfl))
  · intro z _ h
    rcases rowsSearchMiss_split base p fits check (shake ∘ ShakeProjection.address) cache z.1 z.2 h with good | exc
    · exact .inl (.inl good)
    · rcases exception_prior_or_field base p check _ _ _ _ exc with before | collision
      · exact .inl (.inr before)
      · exact .inr collision
  · exact (prEvent_or_le P ok prior).trans (add_le_add (annotatedRows_eligible base I v parsed req source p
      fits check pk nonce reads keys client shake logs ks qWallet qRead qShake ht hx hb hs hw hr hshake fitI) le_rfl)

end DeviceBinding.AnonymousEnrollment.Search
