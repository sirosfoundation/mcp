-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetAuxiliaryPass

/-! # One prefix charge across the link and all scheduled PA seed addresses -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket ENNReal AcceptedTranscript CanonicalFourSlot
open SharedShaReplay.AuxiliaryCommon AuxiliaryXmd

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Read exactly one ordinary B0 for each scheduled field role. Subsequent
trials of the same role use the same word from the public memoized table. -/
def readAllRoleSeeds (root : BindingDigest) : List (Option SMRound) → OracleComp MixedPublicReads Unit
  | [] => pure ()
  | role :: remaining => auxiliarySeedRead (roleInput role root) (roleDST role) >>= fun _ => readAllRoleSeeds root remaining

theorem readAllRoleSeeds_budget (root : BindingDigest) (roles : List (Option SMRound)) :
    IsQueryBoundP (readAllRoleSeeds root roles) prefixHashQuery roles.length := by
  induction roles with
  | nil => exact isQueryBoundP_pure _ _ 0
  | cons role rest ih =>
    simp only [readAllRoleSeeds, List.length_cons, Nat.add_comm rest.length 1]
    exact isQueryBoundP_bind (auxiliarySeedRead_budget _ _) (fun _ _ => ih)

/-- Presence of every previous cell is preserved, and all requested field
seeds are in the completed log. Memoized execution gives their actual values. -/
theorem readAllRoleSeeds_recorded_presence (root : BindingDigest) (roles : List (Option SMRound))
    (before after : List PrefixHashRead)
    (seen : ((),after) ∈ support (recordPrefixFrom (readAllRoleSeeds root roles) before)) :
    (∀ k d, PrefixHashRead.shaAt k before = some d → ∃ value, PrefixHashRead.shaAt k after = some value) ∧
    ∀ role ∈ roles, ∃ seed, PrefixHashRead.shaAt (b0Key (roleInput role root) (roleDST role)) after = some seed := by
  induction roles generalizing before with
  | nil =>
    simp [readAllRoleSeeds, recordPrefixFrom] at seen
    subst before
    simp
    intro k d h
    exact ⟨d,h⟩
  | cons role rest ih =>
    rw [readAllRoleSeeds, recordPrefixFrom_bind, mem_support_bind_iff] at seen
    obtain ⟨⟨seed, older⟩, got, remaining⟩ := seen
    have read := auxiliarySeedRead_recorded _ _ _ _ _ got
    subst older
    obtain ⟨prior, later⟩ := ih _ remaining
    constructor
    · intro k d h
      by_cases same : k = b0Key (roleInput role root) (roleDST role)
      · exact prior k seed (by simp [PrefixHashRead.shaAt, same])
      · exact prior k d (by simp [PrefixHashRead.shaAt, same, h])
    · intro asked member
      rcases List.mem_cons.mp member with rfl | inRest
      · exact prior _ seed (by simp [PrefixHashRead.shaAt])
      · exact later asked inRest

/-- Chronologically appending any number of B0 reads preserves the inner
and outer values used by the actually checked device root. -/
theorem loggedRoot_afterAllRoleSeeds {nonce : AnnexVerifierNonce} {before after : List PrefixHashRead}
    (root : BindingDigest) (roles : List (Option SMRound)) (source : LoggedDeviceRoot nonce before)
    (statement holder : ByteArray) (frame : source.message = deviceMessageAddress statement nonce.val holder)
    (seen : ((),after) ∈ support (recordPrefixFrom (readAllRoleSeeds root roles) before)) :
    ∃ updated : LoggedDeviceRoot nonce after, updated.root = source.root ∧ updated.message = source.message := by
  induction roles generalizing before source with
  | nil =>
    simp [readAllRoleSeeds, recordPrefixFrom] at seen
    subst before
    exact ⟨source,rfl,rfl⟩
  | cons role rest ih =>
    rw [readAllRoleSeeds, recordPrefixFrom_bind, mem_support_bind_iff] at seen
    obtain ⟨⟨seed, older⟩, got, remaining⟩ := seen
    have read := auxiliarySeedRead_recorded _ _ _ _ _ got
    subst older
    let updated := source.afterSeed statement holder (roleInput role root) (roleDST role) frame seed
    exact ih updated frame remaining

variable {limbs N L : Nat} {PK Nonce A : Type}

/-- The selected original's root, then the ordinary seed reads for the
profile's scheduled link and PA roles, on one mixed public table. -/
noncomputable def registeredAllRoleSeedPass (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (tail : ByteArray → Option DeviceBindingTailBytes) (roles : List (Option SMRound))
    (a : A) (nonce : Nonce) : OracleComp MixedPublicReads (Option BindingDigest) := do
  let wire ← produce a nonce
  let reader : Mode1Reader PK Nonce BlsG1 L limbs :=
    fun p pk n wire => registeredMode1Reader base request full p pk (encode n).val wire
  let observed ← runReader (Search.rootedRead reader p (issuerKey a) nonce tail wire)
  match observed.2 with
  | none => pure none
  | some root => (fun _ => some root) <$> readAllRoleSeeds root roles

theorem registeredAllRoleSeedPass_budget (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (tail : ByteArray → Option DeviceBindingTailBytes) (roles : List (Option SMRound))
    (qWallet qReader : Nat) (produceBound : ∀ a n, IsQueryBoundP (produce a n) prefixHashQuery qWallet)
    (fullBound : ∀ pk n wire, IsQueryBoundP (full p pk (encode n).val wire) (fun _ => True) qReader)
    (a : A) (n : Nonce) :
    IsQueryBoundP (registeredAllRoleSeedPass base encode produce p issuerKey request full tail roles a n)
      prefixHashQuery (qWallet + qReader + 2 + roles.length) := by
  unfold registeredAllRoleSeedPass
  rw [show qWallet + qReader + 2 + roles.length = qWallet + ((qReader + 2) + roles.length) by omega]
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
    exact readAllRoleSeeds_budget _ _

/-- SHAKE, transfer or a scheduled field coordinate may be pinned. The
field seed is the actual B0 value in the final memoized public read log. -/
def DeviceRolePin (limbs reps : Nat) (roles : List (Option SMRound)) (root : BindingDigest)
    (before after : List PrefixHashRead) : Prop :=
  (∃ word, PrefixHashRead.shakeRootAt before root = some word) ∨
  (∃ (j : Fin limbs) (i : Fin reps) (word : BindingDigest),
    PrefixHashRead.shaAt (transferAddress root j i) before = some word) ∨
  ∃ role ∈ roles, ∃ seed word,
    PrefixHashRead.shaAt (b0Key (roleInput role root) (roleDST role)) after = some seed ∧
    PrefixHashRead.shaAt (blockKey seed.val 1 (roleDST role)) before = some word

theorem deviceRolePin_logged {base : BbsEphRequest limbs N L} {nonce : AnnexVerifierNonce}
    (before after : List PrefixHashRead) (roles : List (Option SMRound))
    (source : LoggedDeviceRoot nonce after) (pin : DeviceRolePin limbs base.transfer.reps roles source.root before after) :
    LoggedPrefixPin base nonce before after := by
  rcases pin with ⟨word, pin⟩ | ⟨j, i, word, pin⟩ | ⟨role, _, seed, word, read, pin⟩
  · exact .shake source word pin
  · exact .transfer source j i word pin
  · cases role with
    | none => exact .field source 1 0 seed word read pin
    | some round => exact .field source 2 round seed word read pin

theorem registeredAllRoleSeedPass_pin_source (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (sameNonce : ∀ p pk n, (request p pk (encode n).val).nonce = (encode n).val)
    (tail : ByteArray → Option DeviceBindingTailBytes) (roles : List (Option SMRound))
    (a : A) (n : Nonce) (prior older after : List PrefixHashRead) (root : BindingDigest)
    (seen : (some root, after) ∈ support (recordPrefixFrom
      (registeredAllRoleSeedPass base encode produce p issuerKey request full tail roles a n) older))
    (pinned : DeviceRolePin limbs base.transfer.reps roles root prior after) :
    LoggedPrefixPin base (encode n) prior after := by
  simp only [registeredAllRoleSeedPass, recordPrefixFrom_bind, mem_support_bind_iff] at seen
  obtain ⟨⟨wire, walletLog⟩, _, ⟨⟨obs, _ | selectedRoot⟩, fullLog⟩, rooted, done⟩ := seen
  · simp [recordPrefixFrom] at done
  · dsimp only at done
    rw [recordPrefixFrom_map, support_map] at done
    obtain ⟨⟨⟨⟩, outLog⟩, got, outcome⟩ := done
    obtain ⟨rootEq, logEq⟩ := Prod.mk.inj outcome
    change some selectedRoot = some root at rootEq
    change outLog = after at logEq
    cases Option.some.inj rootEq
    subst outLog
    obtain ⟨source, sourceRoot, statement, holder, frame⟩ := loggedDeviceRoot_from_rooted base encode request full sameNonce
      p (issuerKey a) n wire tail obs root walletLog fullLog rooted
    obtain ⟨updated, same, _⟩ := loggedRoot_afterAllRoleSeeds root roles source statement holder frame got
    rw [← sourceRoot, ← same] at pinned
    exact deviceRolePin_logged prior after roles updated pinned

variable [SampleableType Nonce]

/-- A single prefix allowance covers the actual selected root, all transfer
rows, and every scheduled field role. There is one extra B0 read per role,
not per retry, because route selection uses the same base table each time. -/
theorem registeredAllRoleSeedPass_pin_le (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (encodeInj : Function.Injective encode)
    (setup : OracleComp MixedPublicReads (Option A)) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (sameNonce : ∀ p pk n, (request p pk (encode n).val).nonce = (encode n).val)
    (tail : ByteArray → Option DeviceBindingTailBytes) (roles : List (Option SMRound))
    (fits : limbs * base.transfer.reps ≤ 65536) (qPre qWallet qReader : Nat)
    (prefixBound : IsQueryBoundP setup prefixHashQuery qPre)
    (produceBound : ∀ a n, IsQueryBoundP (produce a n) prefixHashQuery qWallet)
    (fullBound : ∀ pk n wire, IsQueryBoundP (full p pk (encode n).val wire) (fun _ => True) qReader)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let finish := registeredAllRoleSeedPass base encode produce p issuerKey request full tail roles
    Pr{let z ← runMixedPublic (recordPrefixAndRun setup (independentNonceSuffix finish)) (fun _ => none)}[
      ∃ n root, z.2.1 = some (n,some root) ∧ DeviceRolePin limbs base.transfer.reps roles root z.2.2.1 z.2.2.2] ≤
    (qPre : ℝ≥0∞) * ν + ((qPre : ℝ≥0∞) * ν + (↑(qWallet + qReader + 2 + roles.length) : ℝ≥0∞) *
      (((9 * qPre : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
  intro finish
  refine (runMixedPublic_le_event_of_open _ _ _ (fun z hz bad => ?_)).trans
    (recordPrefixAndRun_auxPins_le base fits encode encodeInj setup finish qPre (qWallet + qReader + 2 + roles.length)
      prefixBound (registeredAllRoleSeedPass_budget base encode produce p issuerKey request full tail roles qWallet qReader
        produceBound fullBound) ν point)
  obtain ⟨n, root, ok, pin⟩ := bad
  obtain ⟨a, checked⟩ := recordPrefixAndRun_selected_source setup finish n (some root) hz ok
  exact ⟨n, some root, ok, registeredAllRoleSeedPass_pin_source base encode produce p issuerKey request full sameNonce
    tail roles a n z.2.2.1 z.2.2.1 z.2.2.2 root checked pin⟩

end DeviceBinding.AnonymousEnrollment
