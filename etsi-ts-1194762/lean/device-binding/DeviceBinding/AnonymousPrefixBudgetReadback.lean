-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetRegistered
import DeviceBinding.AnonymousMatchedReadback
import DeviceBinding.AnonymousSearchCenter
import DeviceBinding.SharedShaReplayMessage

/-! # On accepting, the registered reader supplies the selected raw nonce address -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket
open SharedShaReplay.AuxiliaryCommon AcceptedTranscript CanonicalFourSlot

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {A B : Type} {L limbs N : Nat} {PK Nonce G1 : Type}

theorem recordPrefixFrom_bind (P : OracleComp MixedPublicReads A)
    (next : A → OracleComp MixedPublicReads B) (reads : List PrefixHashRead) :
    recordPrefixFrom (P >>= next) reads =
      (recordPrefixFrom P reads >>= fun z => recordPrefixFrom (next z.1) z.2) := by
  simp only [recordPrefixFrom, simulateQ_bind, StateT.run_bind]

theorem recordPrefixFrom_forget_eq (P : OracleComp MixedPublicReads A) (reads : List PrefixHashRead) :
    Prod.fst <$> recordPrefixFrom P reads = P := by
  induction P using OracleComp.inductionOn generalizing reads with
  | pure _ => simp [recordPrefixFrom]
  | query_bind q cont ih =>
    rw [recordPrefixFrom_query, map_bind]
    exact bind_congr fun reply => ih reply _

theorem recordPrefixFrom_coins (P : ProbComp A) (reads : List PrefixHashRead) :
    recordPrefixFrom (liftComp P MixedPublicReads) reads =
      (fun r => (r, reads)) <$> liftComp P MixedPublicReads := by
  induction P using OracleComp.inductionOn generalizing reads with
  | pure _ => simp [recordPrefixFrom]
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query]
    change recordPrefixFrom ((MixedPublicReads.query (.inl (.inl q))) >>= fun r =>
      liftComp (cont r) MixedPublicReads) reads = _
    rw [recordPrefixFrom_query, map_bind]
    exact bind_congr fun r => ih r _

/-- Every chosen digest and root in this exact first read is obtained by the
two ordinary SHA queries ordered after the full reader's returned result. -/
theorem rootedRead_normal (read : Mode1Reader PK Nonce G1 L limbs) (p : Profile)
    (pk : PK) (nonce : Nonce) (parseTail : ByteArray → Option DeviceBindingTailBytes) (wire : ByteArray) :
    runReader (Search.rootedRead read p pk nonce parseTail wire) = (do
      match ← runReader (read p pk nonce wire) with
      | none => pure (⟨wire, none⟩, none)
      | some view =>
        let inner ← MixedPublicReads.query (.inl (.inr view.target.message))
        let obs : Search.Observation G1 L limbs := ⟨wire, some ⟨view, inner⟩⟩
        match parseTail wire with
        | none => pure (obs, none)
        | some tail =>
          let root ← MixedPublicReads.query (.inl (.inr (bindingAddress inner tail)))
          pure (obs, some root)) := by
  simp only [Search.rootedRead, Search.observationRead, runReader, bind_assoc, simulateQ_bind]
  apply bind_congr
  rintro (_ | view)
  · simp [Search.bindingRootRead]
  · simp only [pure_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, bind_assoc]
    apply bind_congr
    intro digest
    cases parsed : parseTail wire <;> simp [Search.bindingRootRead, parsed, map_eq_bind_pure_comp]

/-- The final recorded actions distinguish the accepted target's SHA value
from the later binding-root value, and retain the actual full-reader result. -/
theorem rootedRead_recorded_source (read : Mode1Reader PK Nonce G1 L limbs) (p : Profile)
    (pk : PK) (nonce : Nonce) (parseTail : ByteArray → Option DeviceBindingTailBytes) (wire : ByteArray)
    (before after : List PrefixHashRead) (obs : Search.Observation G1 L limbs) (root : BindingDigest)
    (seen : ((obs, some root), after) ∈ support
      (recordPrefixFrom (runReader (Search.rootedRead read p pk nonce parseTail wire)) before)) :
    ∃ acc tail older, obs.wire = wire ∧ obs.accepted = some acc ∧ parseTail wire = some tail ∧
      some acc.view ∈ support (runReader (read p pk nonce wire)) ∧
      after = .sha (bindingAddress acc.digest tail) root :: .sha acc.view.target.message acc.digest :: older := by
  rw [rootedRead_normal, recordPrefixFrom_bind, mem_support_bind_iff] at seen
  obtain ⟨⟨_ | view, older⟩, viewed, rest⟩ := seen
  · simp [recordPrefixFrom] at rest
  · have reachable : some view ∈ support (runReader (read p pk nonce wire)) := by
      rw [← recordPrefixFrom_forget_eq (runReader (read p pk nonce wire)) before, support_map]
      exact ⟨(some view, older), viewed, rfl⟩
    dsimp only at rest
    rw [recordPrefixFrom_query, mem_support_bind_iff] at rest
    obtain ⟨inner, _, rest⟩ := rest
    cases parsed : parseTail wire with
    | none => simp [parsed, recordPrefixFrom] at rest
    | some tail =>
      rw [parsed, recordPrefixFrom_query, mem_support_bind_iff] at rest
      obtain ⟨word, _, done⟩ := rest
      simp only [recordPrefixFrom, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq, Option.some.injEq] at done
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := done
      exact ⟨_, tail, older, rfl, rfl, rfl, reachable, rfl⟩

/-- The exact specification needed from an abstract byte reader. A reader
which can fabricate a successful view need not bind it to its sampled nonce. -/
def KeepsRegisteredNonce (read : Mode1Reader PK Nonce G1 L limbs)
    (encode : Nonce → AnnexVerifierNonce) : Prop :=
  ∀ p pk n wire view, some view ∈ support (runReader (read p pk n wire)) →
    (∀ digest, deviceMessageFitsNonce (.sha view.target.message digest) (encode n)) ∧
    (∀ d tail, view.target.message ≠ bindingAddress d tail)

/-- The selected original's public parser discharges the nonce and address
requirements once its request really uses the sample passed to the reader. -/
theorem registeredMode1Reader_keepsNonce (base : BbsEphRequest limbs N L)
    (encode : Nonce → AnnexVerifierNonce)
    (req : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (nonceRead : ∀ p pk n, (req p pk (encode n).val).nonce = (encode n).val) :
    KeepsRegisteredNonce (fun p pk n wire =>
      registeredMode1Reader base req full p pk (encode n).val wire) encode := by
  intro p pk n wire view seen
  simp only [registeredMode1Reader, runReader, simulateQ_map, support_map] at seen
  obtain ⟨_ | env, _, hout⟩ := seen
  · cases hout
  · let request := req p pk (encode n).val
    change (do
      let ⟨registration, o⟩ ← readRegisteredBbsEphOutput base request env wire
      let layout := registration.native.layout.layout
      pure (canonicalAcceptedView (bbsEphDevicePort registration.native) o o.bbs.statement.domain
        (layout.indexes ∘ layout.position))) = some view at hout
    obtain ⟨⟨registration, o⟩, selected, hView⟩ := Option.bind_eq_some_iff.mp hout
    cases Option.some.inj hView
    constructor
    · exact fun digest => registeredMessageFitsNonce registration (encode n) (nonceRead p pk n) o digest
    · intro d tail
      obtain ⟨statement, holder, message, _, _⟩ :=
        (registeredBbsEph_signingFrame selected (nonceRead p pk n)).2.2
      change (signingTarget (bbsEphDevicePort registration.native) o).message ≠ bindingAddress d tail
      rw [message]
      exact deviceMessageAddress_ne_binding statement (encode n).val holder d tail

end DeviceBinding.AnonymousEnrollment
