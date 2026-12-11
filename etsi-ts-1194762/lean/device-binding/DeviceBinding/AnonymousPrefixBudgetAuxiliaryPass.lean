-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetSeedReads

/-! # Exact first seed selections on the native registered verifier output -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket ENNReal AcceptedTranscript CanonicalFourSlot
open SharedShaReplay.AuxiliaryCommon AuxiliaryXmd

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {limbs N L : Nat} {PK Nonce A : Type}

/-- The selected BBS seed is obtained from the accepting full source on the
submitted wire and the registered parser's BBS payload from that same result. -/
noncomputable def registeredBbsSeedPass (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (a : A) (nonce : Nonce) : OracleComp MixedPublicReads (Option BindingDigest) := do
  let wire ← produce a nonce
  let pk := issuerKey a
  let bytesNonce := (encode nonce).val
  let envelope ← runReader (full p pk bytesNonce wire)
  match envelope.bind (fun env => readRegisteredBbsEphOutput base (request p pk bytesNonce) env wire) with
  | none => pure none
  | some ⟨_,out⟩ => some <$> auxiliarySeedRead (bytes out.bbs.challengePayload) bbsTag

/-- The BBS selector adds exactly one ordinary SHA call after successful
registered parsing, charged in the same post-nonce public budget. -/
theorem registeredBbsSeedPass_budget (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (qWallet qReader : Nat) (produceBound : ∀ a n, IsQueryBoundP (produce a n) prefixHashQuery qWallet)
    (fullBound : ∀ pk n wire, IsQueryBoundP (full p pk (encode n).val wire) (fun _ => True) qReader)
    (a : A) (n : Nonce) :
    IsQueryBoundP (registeredBbsSeedPass base encode produce p issuerKey request full a n)
      prefixHashQuery (qWallet + qReader + 1) := by
  unfold registeredBbsSeedPass
  rw [Nat.add_assoc]
  apply isQueryBoundP_bind (produceBound a n)
  intro wire _
  apply isQueryBoundP_bind (runReader_budget _ _ (fullBound (issuerKey a) n wire))
  rintro (_ | env) _
  · exact isQueryBoundP_pure _ _ _
  · simp only [Option.bind_some]
    split
    · exact isQueryBoundP_pure _ _ _
    · rw [isQueryBoundP_map_iff]
      exact auxiliarySeedRead_budget _ _

/-- The pinned BBS seed from the real post-nonce registered byte check
is one of the checked events of the joint prefix allowance. -/
theorem registeredBbsSeedPass_pin_source (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (sameNonce : ∀ p pk n, (request p pk (encode n).val).nonce = (encode n).val)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (a : A) (n : Nonce) (prior older after : List PrefixHashRead) (seed d : BindingDigest)
    (seen : (some seed, after) ∈ support (recordPrefixFrom
      (registeredBbsSeedPass base encode produce p issuerKey request full a n) older))
    (pinned : PrefixHashRead.bbsFirstAt prior seed = some d) : LoggedPrefixPin base (encode n) prior after := by
  simp only [registeredBbsSeedPass, recordPrefixFrom_bind, mem_support_bind_iff] at seen
  obtain ⟨⟨wire, walletLog⟩, _, ⟨_ | env, fullLog⟩, _, done⟩ := seen
  · simp [recordPrefixFrom] at done
  · simp only [Option.bind_some] at done
    generalize readRegisteredBbsEphOutput base (request p (issuerKey a) (encode n).val) env wire = selected at done
    rcases selected with _ | ⟨reg, out⟩
    · simp [recordPrefixFrom] at done
    · simp only [recordPrefixFrom_map, support_map] at done
      obtain ⟨⟨d', outLog⟩, got, outcome⟩ := done
      obtain ⟨dEq, logEq⟩ := Prod.mk.inj outcome
      change some d' = some seed at dEq
      change outLog = after at logEq
      cases Option.some.inj dEq
      subst outLog
      exact bbsLoggedPin_from_selected reg out (encode n) (sameNonce p (issuerKey a) n) pairing bp2
        prior fullLog after seed d got pinned

/-- The retained successful root is the input to the native field lookup.
Link uses tag 1, each separate PA round uses tag 2. -/
noncomputable def registeredRoleSeedPass (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (tail : ByteArray → Option DeviceBindingTailBytes) (tag : Fin 3) (round : SMRound)
    (a : A) (nonce : Nonce) : OracleComp MixedPublicReads (Option (BindingDigest × BindingDigest)) := do
  let wire ← produce a nonce
  let reader : Mode1Reader PK Nonce BlsG1 L limbs :=
    fun p pk n wire => registeredMode1Reader base request full p pk (encode n).val wire
  let observed ← runReader (Search.rootedRead reader p (issuerKey a) nonce tail wire)
  match observed.2 with
  | none => pure none
  | some root => (fun seed => some (root,seed)) <$>
      auxiliarySeedRead (prefixFieldPayload tag round root) (deviceFieldDST tag)

theorem registeredRoleSeedPass_budget (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (tail : ByteArray → Option DeviceBindingTailBytes) (tag : Fin 3) (round : SMRound)
    (qWallet qReader : Nat) (produceBound : ∀ a n, IsQueryBoundP (produce a n) prefixHashQuery qWallet)
    (fullBound : ∀ pk n wire, IsQueryBoundP (full p pk (encode n).val wire) (fun _ => True) qReader)
    (a : A) (n : Nonce) :
    IsQueryBoundP (registeredRoleSeedPass base encode produce p issuerKey request full tail tag round a n)
      prefixHashQuery (qWallet + qReader + 3) := by
  unfold registeredRoleSeedPass
  rw [show qWallet + qReader + 3 = qWallet + ((qReader + 2) + 1) by omega]
  apply isQueryBoundP_bind (produceBound a n)
  intro wire _
  let reader : Mode1Reader PK Nonce BlsG1 L limbs :=
    fun p pk n wire => registeredMode1Reader base request full p pk (encode n).val wire
  have checked : IsQueryBoundP (reader p (issuerKey a) n wire) (fun _ => True) qReader := by
    change IsQueryBoundP (registeredMode1Reader base request full p (issuerKey a) (encode n).val wire) (fun _ => True) qReader
    rw [registeredMode1Reader, isQueryBoundP_map_iff]
    exact fullBound (issuerKey a) n wire
  apply isQueryBoundP_bind (rootedRead_budget reader tail p (issuerKey a) n wire qReader checked)
  rintro ⟨_, _ | root⟩ _
  · exact isQueryBoundP_pure _ _ _
  · rw [isQueryBoundP_map_iff]
    exact auxiliarySeedRead_budget _ _

/-- A successful role selector is backed by the actual registered root's
two SHA cells as well as the exact field B0 read in that selector. -/
theorem registeredRoleSeedPass_pin_source (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (sameNonce : ∀ p pk n, (request p pk (encode n).val).nonce = (encode n).val)
    (tail : ByteArray → Option DeviceBindingTailBytes) (tag : Fin 3) (round : SMRound)
    (a : A) (n : Nonce) (prior older after : List PrefixHashRead) (root seed d : BindingDigest)
    (seen : (some (root,seed), after) ∈ support (recordPrefixFrom
      (registeredRoleSeedPass base encode produce p issuerKey request full tail tag round a n) older))
    (pinned : PrefixHashRead.shaAt (blockKey seed.val 1 (deviceFieldDST tag)) prior = some d) :
    LoggedPrefixPin base (encode n) prior after := by
  simp only [registeredRoleSeedPass, recordPrefixFrom_bind, mem_support_bind_iff] at seen
  obtain ⟨⟨wire, walletLog⟩, _, ⟨⟨obs, _ | selectedRoot⟩, fullLog⟩, rooted, done⟩ := seen
  · simp [recordPrefixFrom] at done
  · dsimp only at done
    rw [recordPrefixFrom_map, support_map] at done
    obtain ⟨⟨d', outLog⟩, got, outcome⟩ := done
    obtain ⟨seedEq, logEq⟩ := Prod.mk.inj outcome
    change some (selectedRoot,d') = some (root,seed) at seedEq
    change outLog = after at logEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj seedEq)
    subst outLog
    obtain ⟨source, sourceRoot, statement, holder, frame⟩ := loggedDeviceRoot_from_rooted base encode request full sameNonce
      p (issuerKey a) n wire tail obs selectedRoot walletLog fullLog rooted
    rw [← sourceRoot] at got
    exact fieldLoggedPin_from_seed prior fullLog after source statement holder frame tag round d' d got pinned

variable [SampleableType Nonce]

theorem recordPrefixAndRun_selected_source {B : Type} (setup : OracleComp MixedPublicReads (Option A))
    (finish : A → Nonce → OracleComp MixedPublicReads B)
    (n : Nonce) (b : B)
    {z : Option A × Option (Nonce × B) × List PrefixHashRead × List PrefixHashRead}
    (seen : z ∈ support (recordPrefixAndRun setup (independentNonceSuffix finish)))
    (success : z.2.1 = some (n,b)) :
    ∃ a, (b,z.2.2.2) ∈ support (recordPrefixFrom (finish a n) z.2.2.1) := by
  simp only [recordPrefixAndRun, mem_support_bind_iff] at seen
  obtain ⟨⟨_ | a, before⟩, _, ⟨result, after⟩, pass, done⟩ := seen
  · simp [independentNonceSuffix, recordPrefixFrom] at pass
    obtain ⟨rfl, rfl⟩ := pass
    simp_all
  · simp only [support_pure, Set.mem_singleton_iff] at done
    subst z
    simp only [independentNonceSuffix, recordPrefixFrom_bind, recordPrefixFrom_coins,
      recordPrefixFrom_map, bind_map_left, mem_support_bind_iff, support_map] at pass
    obtain ⟨draw, _, ⟨picked, log⟩, pass, resultEq⟩ := pass
    obtain ⟨resultEq, listEq⟩ := Prod.mk.inj resultEq
    subst result
    change log = after at listEq
    subst log
    dsimp only at success ⊢
    obtain ⟨nonceEq, valueEq⟩ := Prod.mk.inj (Option.some.inj success)
    subst draw
    subst picked
    exact ⟨a, pass⟩

/-- Bound the event that the exact BBS route seed computed from the real
producer and accepting byte check was already pinned before the nonce. -/
theorem registeredBbsSeedPass_pin_le (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (encodeInj : Function.Injective encode)
    (setup : OracleComp MixedPublicReads (Option A)) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (sameNonce : ∀ p pk n, (request p pk (encode n).val).nonce = (encode n).val)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (fits : limbs * base.transfer.reps ≤ 65536) (qPre qWallet qReader : Nat)
    (prefixBound : IsQueryBoundP setup prefixHashQuery qPre)
    (produceBound : ∀ a n, IsQueryBoundP (produce a n) prefixHashQuery qWallet)
    (fullBound : ∀ pk n wire, IsQueryBoundP (full p pk (encode n).val wire) (fun _ => True) qReader)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let finish := registeredBbsSeedPass base encode produce p issuerKey request full
    Pr{let z ← runMixedPublic (recordPrefixAndRun setup (independentNonceSuffix finish)) (fun _ => none)}[
      ∃ n seed reply, z.2.1 = some (n,some seed) ∧ PrefixHashRead.bbsFirstAt z.2.2.1 seed = some reply] ≤
    (qPre : ℝ≥0∞) * ν + ((qPre : ℝ≥0∞) * ν + (↑(qWallet + qReader + 1) : ℝ≥0∞) *
      (((9 * qPre : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
  intro finish
  refine (runMixedPublic_le_event_of_open _ _ _ (fun z hz bad => ?_)).trans
    (recordPrefixAndRun_auxPins_le base fits encode encodeInj setup finish qPre (qWallet + qReader + 1) prefixBound
      (registeredBbsSeedPass_budget base encode produce p issuerKey request full qWallet qReader produceBound fullBound) ν point)
  obtain ⟨n, seed, reply, ok, pin⟩ := bad
  obtain ⟨a, checked⟩ := recordPrefixAndRun_selected_source setup finish n (some seed) hz ok
  exact ⟨n, some seed, ok, registeredBbsSeedPass_pin_source base encode produce p issuerKey request full sameNonce pairing bp2
    a n z.2.2.1 z.2.2.1 z.2.2.2 seed reply checked pin⟩

/-- Bound a selected link or PA route's actual pin after computing the
registered device root and making the field B0 read on that root. -/
theorem registeredRoleSeedPass_pin_le (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (encodeInj : Function.Injective encode)
    (setup : OracleComp MixedPublicReads (Option A)) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (sameNonce : ∀ p pk n, (request p pk (encode n).val).nonce = (encode n).val)
    (tail : ByteArray → Option DeviceBindingTailBytes) (tag : Fin 3) (round : SMRound)
    (fits : limbs * base.transfer.reps ≤ 65536) (qPre qWallet qReader : Nat)
    (prefixBound : IsQueryBoundP setup prefixHashQuery qPre)
    (produceBound : ∀ a n, IsQueryBoundP (produce a n) prefixHashQuery qWallet)
    (fullBound : ∀ pk n wire, IsQueryBoundP (full p pk (encode n).val wire) (fun _ => True) qReader)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let finish := registeredRoleSeedPass base encode produce p issuerKey request full tail tag round
    Pr{let z ← runMixedPublic (recordPrefixAndRun setup (independentNonceSuffix finish)) (fun _ => none)}[
      ∃ n root seed reply, z.2.1 = some (n,some (root,seed)) ∧
        PrefixHashRead.shaAt (blockKey seed.val 1 (deviceFieldDST tag)) z.2.2.1 = some reply] ≤
    (qPre : ℝ≥0∞) * ν + ((qPre : ℝ≥0∞) * ν + (↑(qWallet + qReader + 3) : ℝ≥0∞) *
      (((9 * qPre : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
  intro finish
  refine (runMixedPublic_le_event_of_open _ _ _ (fun z hz bad => ?_)).trans
    (recordPrefixAndRun_auxPins_le base fits encode encodeInj setup finish qPre (qWallet + qReader + 3) prefixBound
      (registeredRoleSeedPass_budget base encode produce p issuerKey request full tail tag round qWallet qReader
        produceBound fullBound) ν point)
  obtain ⟨n, root, seed, reply, ok, pin⟩ := bad
  obtain ⟨a, checked⟩ := recordPrefixAndRun_selected_source setup finish n (some (root,seed)) hz ok
  exact ⟨n, some (root,seed), ok, registeredRoleSeedPass_pin_source base encode produce p issuerKey request full sameNonce
    tail tag round a n z.2.2.1 z.2.2.1 z.2.2.2 root seed reply checked pin⟩

/-- Bound all pinned transfer rows at once. The transfer selectors use the
original logged root and do not make a further SHA read to choose their row. -/
theorem registeredTransferRoot_pin_le (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (encodeInj : Function.Injective encode)
    (setup : OracleComp MixedPublicReads (Option A)) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (sameNonce : ∀ p pk n, (request p pk (encode n).val).nonce = (encode n).val)
    (tail : ByteArray → Option DeviceBindingTailBytes)
    (fits : limbs * base.transfer.reps ≤ 65536) (qPre qWallet qReader : Nat)
    (prefixBound : IsQueryBoundP setup prefixHashQuery qPre)
    (produceBound : ∀ a n, IsQueryBoundP (produce a n) prefixHashQuery qWallet)
    (fullBound : ∀ pk n wire, IsQueryBoundP (full p pk (encode n).val wire) (fun _ => True) qReader)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let reader : Mode1Reader PK Nonce BlsG1 L limbs :=
      fun p pk n wire => registeredMode1Reader base request full p pk (encode n).val wire
    let finish := rootedOriginalPass produce p issuerKey reader tail
    Pr{let z ← runMixedPublic (recordPrefixAndRun setup (independentNonceSuffix finish)) (fun _ => none)}[
      ∃ (n : Nonce) (obs : Search.Observation BlsG1 L limbs) (root : BindingDigest)
        (j : Fin limbs) (i : Fin base.transfer.reps) (reply : BindingDigest),
        z.2.1 = some (n,obs,some root) ∧ PrefixHashRead.shaAt (transferAddress root j i) z.2.2.1 = some reply] ≤
    (qPre : ℝ≥0∞) * ν + ((qPre : ℝ≥0∞) * ν + (↑(qWallet + qReader + 2) : ℝ≥0∞) *
      (((9 * qPre : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
  intro reader finish
  refine (runMixedPublic_le_event_of_open _ _ _ (fun z hz bad => ?_)).trans
    (recordPrefixAndRun_auxPins_le base fits encode encodeInj setup finish qPre (qWallet + qReader + 2) prefixBound ?_ ν point)
  · obtain ⟨n, obs, root, j, i, reply, ok, pin⟩ := bad
    obtain ⟨a, checked⟩ := recordPrefixAndRun_selected_source setup finish n (obs,some root) hz ok
    change ((obs, some root), z.2.2.2) ∈ support (recordPrefixFrom
      (rootedOriginalPass produce p issuerKey reader tail a n) z.2.2.1) at checked
    rw [rootedOriginalPass, recordPrefixFrom_bind, mem_support_bind_iff] at checked
    obtain ⟨⟨wire, older⟩, _, rooted⟩ := checked
    obtain ⟨source, sourceRoot, _, _, _⟩ := loggedDeviceRoot_from_rooted base encode request full sameNonce
      p (issuerKey a) n wire tail obs root older z.2.2.2 rooted
    rw [← sourceRoot] at pin
    exact ⟨n, (obs,some root), ok, .transfer source j i reply pin⟩
  · intro a n
    rw [show qWallet + qReader + 2 = qWallet + (qReader + 2) by omega]
    unfold finish rootedOriginalPass
    apply isQueryBoundP_bind (produceBound a n)
    intro wire _
    apply rootedRead_budget
    change IsQueryBoundP (registeredMode1Reader base request full p (issuerKey a) (encode n).val wire) (fun _ => True) qReader
    rw [registeredMode1Reader, isQueryBoundP_map_iff]
    exact fullBound (issuerKey a) n wire

end DeviceBinding.AnonymousEnrollment
