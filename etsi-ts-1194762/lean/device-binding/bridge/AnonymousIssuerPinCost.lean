-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerPrefixCache

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime.JointRegistration
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary ENNReal
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

/-! The historical setup trace is appended to the prefix for target
selection. The post trace used as a witness contains exactly the same reads
as in the original game. Its old values are never resampled. -/

variable {A B Nonce PK : Type} {limbs N L : Nat}

private theorem sha_append (k : ByteArray) (d : BindingDigest)
    (log tail : List PrefixHashRead) (seen : PrefixHashRead.shaAt k log = some d) :
    PrefixHashRead.shaAt k (log ++ tail) = some d := by
  induction log with
  | nil => cases seen
  | cons r rs ih =>
    cases r with
    | shake => exact ih seen
    | sha key v =>
      by_cases h : k = key
      · simpa [PrefixHashRead.shaAt,h] using seen
      · simp only [PrefixHashRead.shaAt,ite_eq_right h] at seen
        simpa [PrefixHashRead.shaAt,h] using ih seen

private theorem extended_sound (P : OracleComp MixedPublicReads A)
    (shake : ByteArray → Prefix128) (log old : List PrefixHashRead) (table : Cache)
    (agrees : ∀ k, PrefixHashRead.shaAt k (log ++ old) = table k)
    {out : (A × List PrefixHashRead) × Cache}
    (seen : out ∈ support (runPublic (fixedMixedShake shake (recordPrefixFrom P log)) table)) :
    ∀ k, PrefixHashRead.shaAt k (out.1.2 ++ old) = out.2 k := by
  refine (recordPrefixFrom_sha_sound P shake (log ++ old) table agrees
    (out := ((out.1.1,out.1.2 ++ old),out.2)) ?_).2
  rw [record_append]
  simp only [fixedMixedShake, runPublic, simulateQ_map, StateT.run_map, support_map]
  exact ⟨_,seen,rfl⟩

variable (prior : List PrefixHashRead) (initial : Cache)
    (live : ∀ k, PrefixHashRead.shaAt k prior = initial k)

include live in
private theorem digestTargets {A B : Type} (setup : OracleComp MixedPublicReads A)
    (suffix : A → OracleComp MixedPublicReads B) (targets : List PrefixHashRead → Finset BindingDigest)
    (perQuery qPrefix qPost : Nat)
    (card : ∀ reads, (targets reads).card ≤ perQuery * reads.length)
    (prefixBudget : IsQueryBoundP setup prefixHashQuery qPrefix)
    (postBudget : ∀ a, IsQueryBoundP (suffix a) prefixHashQuery qPost) :
    Pr{let z ← runMixedPublic (recordPrefixAndRun setup suffix) initial}[
      NewPrefixDigest (fun k => PrefixHashRead.shaAt k (z.2.2.1 ++ prior))
        (fun k => PrefixHashRead.shaAt k z.2.2.2) (targets (z.2.2.1 ++ prior))] ≤
      (qPost : ℝ≥0∞) * (((perQuery * (qPrefix + prior.length) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  apply runMixedPublic_le_of_fixedShake
  intro shake
  unfold recordPrefixAndRun
  rw [rawRun_bindFixed]
  apply prEvent_bind_le_of_forall_le_of_support
  rintro ⟨⟨a, reads⟩, table⟩ supported
  have pre := extended_sound setup shake [] prior initial live supported
  have nReads := recordPrefix_length setup qPrefix prefixBudget
    (reached_of_simulateQ _ _ (reached_of_simulateQ_run _ _ _ supported))
  have nTargets := (card (reads ++ prior)).trans (Nat.mul_le_mul_left perQuery
    (by simpa only [List.length_append] using Nat.add_le_add_right nReads prior.length))
  let program := fixedMixedShake shake (recordPrefixFrom (suffix a) reads)
  have fresh := newPrefixDigest_le program qPost
    (recordPrefixFrom_fixedShake_budget (suffix a) qPost (postBudget a) shake reads) table
      (targets (reads ++ prior))
  rw [rawRun_bindFixed]
  simp only [fixedMixedShake, simulateQ_pure, runPublic, StateT.run_pure]
  let project (out : (B × List PrefixHashRead) × Cache) := ((a, out.1.1, reads, out.1.2), out.2)
  change Pr{let z ← runPublic program table >>= pure ∘ project}[
    NewPrefixDigest (fun k => PrefixHashRead.shaAt k (z.1.2.2.1 ++ prior))
      (fun k => PrefixHashRead.shaAt k z.1.2.2.2) (targets (z.1.2.2.1 ++ prior))] ≤ _
  rw [← map_eq_bind_pure_comp, prEvent_map]
  refine (prEvent_mono_of_support _ _ _ (fun z hz bad => ?_)).trans
    (fresh.trans (mul_le_mul' le_rfl (ENNReal.div_le_div_right (Nat.cast_le.mpr nTargets) _)))
  obtain ⟨k, d, wasEmpty, assigned, wanted⟩ := bad
  have post := extended_sound (suffix a) shake reads prior table pre hz
  exact ⟨k, d, (pre k).symm.trans wasEmpty, (post k).symm.trans (sha_append k d _ prior assigned), wanted⟩

variable [SampleableType Nonce]

private theorem nonceTargets (setup : OracleComp MixedPublicReads (Option A))
    (finish : A → Nonce → OracleComp MixedPublicReads B) (q : Nat)
    (budget : IsQueryBoundP setup prefixHashQuery q) (fits : PrefixHashRead → Nonce → Prop)
    (unique : ∀ k n m, fits k n → fits k m → n = m)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    Pr{let z ← runMixedPublic (recordPrefixAndRun setup (independentNonceSuffix finish)) initial}[
      ∃ n b, z.2.1 = some (n,b) ∧ PrefixNonceHit fits (z.2.2.1 ++ prior) n] ≤ ((q + prior.length : Nat) : ℝ≥0∞) * ν := by
  apply runMixedPublic_le_of_fixedPublic
  intro sha shake
  unfold recordPrefixAndRun
  rw [fixedPublic_bind]
  apply prEvent_bind_le_of_forall_le_of_support
  rintro ⟨_ | a, reads⟩ reachable
  · simp [independentNonceSuffix, recordPrefixFrom, fixedPublic, fixedMixedShake]
  · have size := recordPrefix_length setup q budget (fixedPublic_support sha shake _ reachable)
    have h := prefixNonceHit_le ($ᵗ Nonce) fits unique ν point (reads ++ prior)
    simp only [independentNonceSuffix, recordPrefixFrom_bind, recordPrefixFrom_coins,
      recordPrefixFrom_map, bind_map_left, bind_assoc, fixedPublic_bind, fixedPublic_coins]
    refine (prEvent_bind_le_prEvent_of_support _ _ (PrefixNonceHit fits (reads ++ prior)) _ ?_).trans
      (h.trans (mul_le_mul' (Nat.cast_le.mpr (by simpa only [List.length_append] using Nat.add_le_add_right size prior.length)) le_rfl))
    intro n _ notHit
    apply le_antisymm _ bot_le
    apply prEvent_bind_le_of_forall_le_of_support
    intro r _
    simp [fixedPublic, fixedMixedShake, notHit]

omit [SampleableType Nonce] in
/-- Properties local to the support of the open program continue to apply
when real memoized public SHA/SHAKE are run from an empty SHA table. -/
private theorem eventOpen (P : OracleComp MixedPublicReads A) (bad charge : A → Prop)
    (covered : ∀ z ∈ support P, bad z → charge z) :
    Pr{let z ← runMixedPublic P initial}[bad z] ≤
      Pr{let z ← runMixedPublic P initial}[charge z] := by
  have exce : Pr{let z ← runMixedPublic P initial}[z ∉ support P] ≤ 0 := by
    apply runMixedPublic_le_of_fixedPublic
    intro sha shake
    exact (prEvent_mono_of_support _ _ (fun _ => False)
      (fun z hz bad => bad (fixedPublic_support sha shake P hz))).trans (by simp)
  calc
    _ ≤ Pr{let z ← runMixedPublic P initial}[charge z ∨ z ∉ support P] := by
      apply prEvent_mono
      intro z badz
      by_cases supported : z ∈ support P
      · exact Or.inl (covered z supported badz)
      · exact Or.inr supported
    _ ≤ _ := (prEvent_or_le _ _ _).trans ((add_le_add le_rfl exce).trans_eq (add_zero _))

private def history (reads : List PrefixHashRead) : Cache := fun k => PrefixHashRead.shaAt k reads

include live in
private theorem auxPins (base : BbsEphRequest limbs N L)
    (fits : limbs * base.transfer.reps ≤ 65536)
    (encode : Nonce → AnnexVerifierNonce) (encodeInj : Function.Injective encode)
    (setup : OracleComp MixedPublicReads (Option A)) (finish : A → Nonce → OracleComp MixedPublicReads B)
    (qPrefix qPost : Nat) (prefixBound : IsQueryBoundP setup prefixHashQuery qPrefix)
    (postBound : ∀ a n, IsQueryBoundP (finish a n) prefixHashQuery qPost)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    Pr{let z ← runMixedPublic (recordPrefixAndRun setup (independentNonceSuffix finish)) initial}[
      ∃ n b, z.2.1 = some (n,b) ∧ LoggedPrefixPin base (encode n) (z.2.2.1 ++ prior) z.2.2.2] ≤
    ((qPrefix + prior.length : Nat) : ℝ≥0∞) * ν + (((qPrefix + prior.length : Nat) : ℝ≥0∞) * ν + (qPost : ℝ≥0∞) *
      (((9 * (qPrefix + prior.length) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
  let run := runMixedPublic (recordPrefixAndRun setup (independentNonceSuffix finish)) initial
  let device := fun z : Option A × Option (Nonce × B) × List PrefixHashRead × List PrefixHashRead =>
    ∃ n b, z.2.1 = some (n,b) ∧ PrefixNonceHit (fun r n => deviceMessageFitsNonce r (encode n)) (z.2.2.1 ++ prior) n
  let bbs := fun z : Option A × Option (Nonce × B) × List PrefixHashRead × List PrefixHashRead =>
    ∃ n b, z.2.1 = some (n,b) ∧ PrefixNonceHit (fun r n => bbsB0FitsNonce base r (encode n)) (z.2.2.1 ++ prior) n
  let hit := fun z : Option A × Option (Nonce × B) × List PrefixHashRead × List PrefixHashRead =>
    NewPrefixDigest (history (z.2.2.1 ++ prior)) (history z.2.2.2) (prefixCoordinateTargets limbs base.transfer.reps (z.2.2.1 ++ prior))
  refine (prEvent_mono run _ (fun z => device z ∨ bbs z ∨ hit z) (fun z pin => ?_)).trans ?_
  · obtain ⟨n, b, retained, pinned⟩ := pin
    rcases loggedPrefixPin_charged base fits (encode n) (z.2.2.1 ++ prior) z.2.2.2 pinned with direct | direct | fresh
    · exact Or.inl ⟨n,b,retained,direct⟩
    · exact Or.inr (Or.inl ⟨n,b,retained,direct⟩)
    · exact Or.inr (Or.inr fresh)
  · refine (prEvent_or_le run _ _).trans (add_le_add ?_ ((prEvent_or_le run _ _).trans (add_le_add ?_ ?_)))
    · exact nonceTargets prior initial setup finish qPrefix prefixBound
        (fun r n => deviceMessageFitsNonce r (encode n))
        (fun r _ _ hn hm => encodeInj (deviceMessageFitsNonce_unique r _ _ hn hm)) ν point
    · exact nonceTargets prior initial setup finish qPrefix prefixBound
        (fun r n => bbsB0FitsNonce base r (encode n))
        (fun r _ _ hn hm => encodeInj (bbsB0FitsNonce_unique base r _ _ hn hm)) ν point
    · refine digestTargets prior initial live setup _ (prefixCoordinateTargets limbs base.transfer.reps)
        9 qPrefix qPost (prefixCoordinateTargets_card limbs base.transfer.reps) prefixBound ?_
      rintro (_ | a)
      · exact isQueryBoundP_pure _ _ _
      · rw [independentNonceSuffix, ← Nat.zero_add qPost]
        apply isQueryBoundP_bind (liftCoins_budget _)
        intro n _
        rw [isQueryBoundP_map_iff]
        simpa only [Nat.zero_add] using postBound a n

include live in
theorem priorPins (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (encodeInj : Function.Injective encode)
    (setup : OracleComp MixedPublicReads (Option A)) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (sameNonce : ∀ p pk n, (request p pk (encode n).val).nonce = (encode n).val)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (tail : ByteArray → Option DeviceBindingTailBytes) (roles : List (Option SMRound))
    (fits : limbs * base.transfer.reps ≤ 65536) (qPre qWallet qReader : Nat)
    (prefixBound : IsQueryBoundP setup prefixHashQuery qPre)
    (produceBound : ∀ a n, IsQueryBoundP (produce a n) prefixHashQuery qWallet)
    (fullBound : ∀ pk n wire, IsQueryBoundP (full p pk (encode n).val wire) (fun _ => True) qReader)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let finish := registeredAllPinPass base encode produce p issuerKey request full tail roles
    Pr{let z ← runMixedPublic (recordPrefixAndRun setup (independentNonceSuffix finish)) initial}[
      ∃ n root seed, z.2.1 = some (n,some (root,seed)) ∧
        AnyRegisteredPrefixPin limbs base.transfer.reps roles root seed (z.2.2.1 ++ prior) z.2.2.2] ≤
    ((qPre + prior.length : Nat) : ℝ≥0∞) * ν + (((qPre + prior.length : Nat) : ℝ≥0∞) * ν + (↑(qWallet + qReader + 3 + roles.length) : ℝ≥0∞) *
      (((9 * (qPre + prior.length) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
  intro finish
  refine (eventOpen initial _ _ _ (fun z hz bad => ?_)).trans
    (auxPins prior initial live base fits encode encodeInj setup finish qPre (qWallet + qReader + 3 + roles.length)
      prefixBound (registeredAllPinPass_budget base encode produce p issuerKey request full tail roles qWallet qReader
        produceBound fullBound) ν point)
  obtain ⟨n, root, seed, ok, pin⟩ := bad
  obtain ⟨a, checked⟩ := recordPrefixAndRun_selected_source setup finish n (some (root,seed)) hz ok
  exact ⟨n, some (root,seed), ok, registeredAllPinPass_pin_source base encode produce p issuerKey request full sameNonce
    pairing bp2 tail roles a n (z.2.2.1 ++ prior) z.2.2.1 z.2.2.2 root seed checked pin⟩


end
end DeviceBinding.AnonymousEnrollment.Search.Runtime.JointRegistration
