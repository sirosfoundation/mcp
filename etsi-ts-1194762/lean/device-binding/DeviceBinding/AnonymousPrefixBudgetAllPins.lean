-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetAllRoles
import DeviceBinding.AnonymousMatchedSnapshot

/-! # The common registered original and the joint recorded prefix-pin test -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket ENNReal AcceptedTranscript CanonicalFourSlot
open SharedShaReplay.AuxiliaryCommon AuxiliaryXmd

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def readRawBinding (message : ByteArray) (tail : DeviceBindingTailBytes) :
    OracleComp MixedPublicReads (BindingDigest × BindingDigest) := do
  let inner : BindingDigest ← MixedPublicReads.query (.inl (.inr message))
  let root : BindingDigest ← MixedPublicReads.query (.inl (.inr (bindingAddress inner tail)))
  pure (inner,root)

private theorem readRawBinding_budget (message : ByteArray) (tail : DeviceBindingTailBytes) :
    IsQueryBoundP (readRawBinding message tail) prefixHashQuery 2 := by
  unfold readRawBinding
  apply isQueryBoundP_bind (n := 1) (m := 1) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
  intro _ _
  exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
    (fun _ _ => isQueryBoundP_pure _ _ 0)

private theorem readRawBinding_recorded (message : ByteArray) (tail : DeviceBindingTailBytes)
    (before after : List PrefixHashRead) (inner root : BindingDigest)
    (seen : ((inner,root),after) ∈ support (recordPrefixFrom (readRawBinding message tail) before)) :
    after = .sha (bindingAddress inner tail) root :: .sha message inner :: before := by
  unfold readRawBinding at seen
  rw [recordPrefixFrom_query, mem_support_bind_iff] at seen
  obtain ⟨i, _, seen⟩ := seen
  rw [recordPrefixFrom_query, mem_support_bind_iff] at seen
  obtain ⟨r, _, done⟩ := seen
  simp only [recordPrefixFrom, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at done
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := done
  rfl

variable {limbs N L : Nat} {PK Nonce A : Type}

/-- The shared registered original uses one producer pass, one full check,
its two binding SHA reads and one B0 read per distinct field role plus BBS. -/
noncomputable def registeredAllPinPass (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (tail : ByteArray → Option DeviceBindingTailBytes) (roles : List (Option SMRound))
    (a : A) (nonce : Nonce) : OracleComp MixedPublicReads (Option (BindingDigest × BindingDigest)) := do
  let wire ← produce a nonce
  let req := request p (issuerKey a) (encode nonce).val
  let envelope ← runReader (full p (issuerKey a) (encode nonce).val wire)
  match envelope.bind (fun env => readRegisteredBbsEphOutput base req env wire), tail wire with
  | some ⟨reg,out⟩, some parsed => do
      let message := (signingTarget (bbsEphDevicePort reg.native) out).message
      let (_,root) ← readRawBinding message parsed
      readAllRoleSeeds root roles
      let seed ← auxiliarySeedRead (bytes out.bbs.challengePayload) bbsTag
      pure (some (root,seed))
  | _, _ => pure none

theorem registeredAllPinPass_budget (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (tail : ByteArray → Option DeviceBindingTailBytes) (roles : List (Option SMRound))
    (qWallet qReader : Nat) (produceBound : ∀ a n, IsQueryBoundP (produce a n) prefixHashQuery qWallet)
    (fullBound : ∀ pk n wire, IsQueryBoundP (full p pk (encode n).val wire) (fun _ => True) qReader)
    (a : A) (n : Nonce) :
    IsQueryBoundP (registeredAllPinPass base encode produce p issuerKey request full tail roles a n)
      prefixHashQuery (qWallet + qReader + 3 + roles.length) := by
  unfold registeredAllPinPass
  rw [show qWallet + qReader + 3 + roles.length = qWallet + (qReader + (2 + (roles.length + 1))) by omega]
  apply isQueryBoundP_bind (produceBound a n)
  intro wire _
  apply isQueryBoundP_bind (runReader_budget _ _ (fullBound (issuerKey a) n wire))
  rintro (_ | env) _
  · exact isQueryBoundP_pure _ _ _
  · simp only [Option.bind_some]
    generalize readRegisteredBbsEphOutput base (request p (issuerKey a) (encode n).val) env wire = selected
    cases selected with
    | none => exact isQueryBoundP_pure _ _ _
    | some selected =>
      obtain ⟨reg,out⟩ := selected
      cases ht : tail wire with
      | none => exact isQueryBoundP_pure _ _ _
      | some parsed =>
        apply isQueryBoundP_bind (readRawBinding_budget _ _)
        rintro ⟨_,root⟩ _
        apply isQueryBoundP_bind (readAllRoleSeeds_budget root roles)
        intro _ _
        exact isQueryBoundP_bind (m := 0) (auxiliarySeedRead_budget _ _) (fun _ _ => isQueryBoundP_pure _ _ 0)

private theorem readAllRoleSeeds_fixed (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (root : BindingDigest) (roles : List (Option SMRound)) :
    fixedPublic sha shake (readAllRoleSeeds root roles) = pure () := by
  induction roles with
  | nil => rfl
  | cons role rest ih =>
    rw [readAllRoleSeeds, fixedPublic_bind, ih]
    rfl

/-- Observing the field B0 cells before route selection preserves the
original's result, with all subsequent public use of the same table. -/
theorem registeredAllPinPass_fixed (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (tail : ByteArray → Option DeviceBindingTailBytes) (roles : List (Option SMRound))
    (a : A) (n : Nonce) (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    fixedPublic sha shake (registeredAllPinPass base encode produce p issuerKey request full tail roles a n) =
      fixedPublic sha shake (registeredAllPinPass base encode produce p issuerKey request full tail [] a n) := by
  simp only [registeredAllPinPass, fixedPublic_bind]
  apply bind_congr
  intro wire
  apply bind_congr
  rintro (_ | env)
  · rfl
  · simp only [Option.bind_some]
    generalize readRegisteredBbsEphOutput base (request p (issuerKey a) (encode n).val) env wire = selected
    cases selected with
    | none => rfl
    | some selected =>
      obtain ⟨reg,out⟩ := selected
      cases ht : tail wire with
      | none => rfl
      | some parsed =>
        rw [fixedPublic_bind, fixedPublic_bind]
        apply bind_congr
        rintro ⟨inner,root⟩
        simp only [fixedPublic_bind, readAllRoleSeeds_fixed, pure_bind]

/-- Read the common center on one frozen public table. -/
noncomputable def registeredCenterAt (base : BbsEphRequest limbs N L)
    (request : AnnexPresentationRequest) (actual : Option Octets)
    (tail : ByteArray → Option DeviceBindingTailBytes) (wire : ByteArray)
    (sha : ByteArray → BindingDigest) : Option (BindingDigest × BindingDigest) :=
  match actual.bind (fun env => readRegisteredBbsEphOutput base request env wire), tail wire with
  | some ⟨reg,out⟩, some parsed =>
    let message := (signingTarget (bbsEphDevicePort reg.native) out).message
    some (sha (bindingAddress (sha message) parsed), sha (b0Key (bytes out.bbs.challengePayload) bbsTag))
  | _, _ => none

theorem registeredAllPinPass_fixedCenter (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (tail : ByteArray → Option DeviceBindingTailBytes) (roles : List (Option SMRound))
    (a : A) (n : Nonce) (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    fixedPublic sha shake (registeredAllPinPass base encode produce p issuerKey request full tail roles a n) =
      (fun wire => registeredCenterAt base (request p (issuerKey a) (encode n).val)
        (evalVerifierReads sha shake (full p (issuerKey a) (encode n).val wire)) tail wire sha) <$>
        fixedPublic sha shake (produce a n) := by
  rw [map_eq_bind_pure_comp]
  simp only [registeredAllPinPass, fixedPublic_bind, fixedPublic_runReader, pure_bind]
  apply bind_congr
  intro wire
  simp only [Function.comp_apply, registeredCenterAt]
  cases evalVerifierReads sha shake (full p (issuerKey a) (encode n).val wire) with
  | none => rfl
  | some env =>
    simp only [Option.bind_some]
    generalize readRegisteredBbsEphOutput base (request p (issuerKey a) (encode n).val) env wire = selected
    cases selected with
    | none => rfl
    | some selected =>
      obtain ⟨reg,out⟩ := selected
      cases ht : tail wire with
      | none => rfl
      | some parsed =>
        simp only [fixedPublic_bind, readAllRoleSeeds_fixed, pure_bind]
        rfl

/-- All the masks are derived from a single accepted registered wire, one
nonce and one memoized public SHA table. -/
def AnyRegisteredPrefixPin (limbs reps : Nat) (roles : List (Option SMRound)) (root seed : BindingDigest)
    (before after : List PrefixHashRead) : Prop :=
  DeviceRolePin limbs reps roles root before after ∨ ∃ word, PrefixHashRead.bbsFirstAt before seed = some word

theorem registeredAllPinPass_pin_source (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce) (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
    (p : Profile) (issuerKey : A → PK) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (sameNonce : ∀ p pk n, (request p pk (encode n).val).nonce = (encode n).val)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (tail : ByteArray → Option DeviceBindingTailBytes) (roles : List (Option SMRound))
    (a : A) (n : Nonce) (prior older after : List PrefixHashRead) (root seed : BindingDigest)
    (seen : (some (root,seed), after) ∈ support (recordPrefixFrom
      (registeredAllPinPass base encode produce p issuerKey request full tail roles a n) older))
    (pin : AnyRegisteredPrefixPin limbs base.transfer.reps roles root seed prior after) :
    LoggedPrefixPin base (encode n) prior after := by
  simp only [registeredAllPinPass, recordPrefixFrom_bind, mem_support_bind_iff] at seen
  obtain ⟨⟨wire, walletLog⟩, _, ⟨_ | env, fullLog⟩, _, done⟩ := seen
  · simp [recordPrefixFrom] at done
  · simp only [Option.bind_some] at done
    generalize hSelected : readRegisteredBbsEphOutput base (request p (issuerKey a) (encode n).val) env wire = selected at done
    rcases selected with _ | ⟨reg,out⟩
    · simp [recordPrefixFrom] at done
    · cases hTail : tail wire with
      | none => simp [hTail, recordPrefixFrom] at done
      | some parsed =>
        rw [hTail] at done
        simp only [recordPrefixFrom_bind, mem_support_bind_iff] at done
        obtain ⟨⟨⟨inner,root'⟩,rootLog⟩, binding, ⟨⟨⟩,roleLog⟩, fields, ⟨seed',seedLog⟩, bbs, done⟩ := done
        simp only [recordPrefixFrom, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq, Option.some.injEq] at done
        obtain ⟨⟨rootEq,seedEq⟩,logEq⟩ := done
        subst root'
        subst seed'
        subst seedLog
        rcases pin with device | ⟨word, bbsPin⟩
        · let message := (signingTarget (bbsEphDevicePort reg.native) out).message
          have framing := (registeredBbsEph_signingFrame hSelected (sameNonce p (issuerKey a) n)).2.2
          obtain ⟨statement, holder, frame, _, _⟩ := framing
          have distinct : message ≠ bindingAddress inner parsed := by
            change message = deviceMessageAddress statement (encode n).val holder at frame
            rw [frame]
            exact deviceMessageAddress_ne_binding _ _ _ _ _
          have logRoot := readRawBinding_recorded message parsed _ _ inner root binding
          let source : LoggedDeviceRoot (encode n) rootLog :=
            ⟨message,parsed,inner,root,registeredMessageFitsNonce reg (encode n) (sameNonce p (issuerKey a) n) out inner,
              by change PrefixHashRead.shaAt _ _ = _; simp [logRoot, PrefixHashRead.shaAt, distinct],
              by change PrefixHashRead.shaAt _ _ = _; simp [logRoot, PrefixHashRead.shaAt]⟩
          obtain ⟨preserved, eqRoot, eqMessage⟩ :=
            loggedRoot_afterAllRoleSeeds root roles source statement holder frame fields
          have afterSeed := auxiliarySeedRead_recorded _ _ _ _ _ bbs
          subst after
          let complete := preserved.afterSeed statement holder (bytes out.bbs.challengePayload) bbsTag (eqMessage.trans frame) seed
          apply deviceRolePin_logged prior _ roles complete
          change DeviceRolePin limbs base.transfer.reps roles preserved.root prior _
          rw [eqRoot]
          exact device
        · exact bbsLoggedPin_from_selected reg out (encode n) (sameNonce p (issuerKey a) n) pairing bp2
            prior roleLog after seed word bbs bbsPin

variable [SampleableType Nonce]

/-- One bound for the joint registered prefix-pin event. The actual original
uses one full reader and three fixed SHA reads, followed by one B0 query per
selected field role. Every pin is scored against the very same pre-nonce log. -/
theorem registeredAllPinPass_pin_le (base : BbsEphRequest limbs N L)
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
    Pr{let z ← runMixedPublic (recordPrefixAndRun setup (independentNonceSuffix finish)) (fun _ => none)}[
      ∃ n root seed, z.2.1 = some (n,some (root,seed)) ∧
        AnyRegisteredPrefixPin limbs base.transfer.reps roles root seed z.2.2.1 z.2.2.2] ≤
    (qPre : ℝ≥0∞) * ν + ((qPre : ℝ≥0∞) * ν + (↑(qWallet + qReader + 3 + roles.length) : ℝ≥0∞) *
      (((9 * qPre : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
  intro finish
  refine (runMixedPublic_le_event_of_open _ _ _ (fun z hz bad => ?_)).trans
    (recordPrefixAndRun_auxPins_le base fits encode encodeInj setup finish qPre (qWallet + qReader + 3 + roles.length)
      prefixBound (registeredAllPinPass_budget base encode produce p issuerKey request full tail roles qWallet qReader
        produceBound fullBound) ν point)
  obtain ⟨n, root, seed, ok, pin⟩ := bad
  obtain ⟨a, checked⟩ := recordPrefixAndRun_selected_source setup finish n (some (root,seed)) hz ok
  exact ⟨n, some (root,seed), ok, registeredAllPinPass_pin_source base encode produce p issuerKey request full sameNonce
    pairing bp2 tail roles a n z.2.2.1 z.2.2.1 z.2.2.2 root seed checked pin⟩

end DeviceBinding.AnonymousEnrollment
