-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetAuxiliary

/-! # The registered BBS and field first-block seeds are ordinary SHA reads -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket ENNReal AcceptedTranscript CanonicalFourSlot
open SharedShaReplay.AuxiliaryCommon AuxiliaryXmd

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The unframed base-table input for the seed read preceding a first-block
replacement. Framing in the physical reduction uses `replayAddress 0`. -/
def auxiliarySeedRead (payload dst : ByteArray) : OracleComp MixedPublicReads BindingDigest :=
  MixedPublicReads.query (.inl (.inr (b0Key payload dst)))

theorem auxiliarySeedRead_budget (payload dst : ByteArray) :
    IsQueryBoundP (auxiliarySeedRead payload dst) prefixHashQuery 1 :=
  (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)

theorem auxiliarySeedRead_recorded (payload dst : ByteArray) (before after : List PrefixHashRead)
    (seed : BindingDigest) (seen : (seed,after) ∈ support (recordPrefixFrom (auxiliarySeedRead payload dst) before)) :
    after = .sha (b0Key payload dst) seed :: before := by
  change (seed,after) ∈ support ((fun d => (d, .sha (b0Key payload dst) d :: before)) <$>
    (auxiliarySeedRead payload dst)) at seen
  rw [support_map] at seen
  obtain ⟨d, _, hd⟩ := seen
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
  rfl

variable {limbs N L : Nat} {base : BbsEphRequest limbs N L}

/-- A successful registered decoder identifies the canonical signing address
at the sampled nonce. The full verifier's hidden implementation is irrelevant
to the framing, which is independently checked by the registered decoder. -/
theorem registeredReader_messageFrame {PK Nonce : Type}
    (base : BbsEphRequest limbs N L) (encode : Nonce → AnnexVerifierNonce)
    (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (sameNonce : ∀ p pk n, (request p pk (encode n).val).nonce = (encode n).val)
    (p : Profile) (pk : PK) (n : Nonce) (wire : ByteArray) (view : AcceptedView BlsG1 L limbs)
    (seen : some view ∈ support (runReader (registeredMode1Reader base request full p pk (encode n).val wire))) :
    ∃ statement holder, view.target.message = deviceMessageAddress statement (encode n).val holder := by
  simp only [registeredMode1Reader, runReader, simulateQ_map, support_map] at seen
  obtain ⟨_ | env, _, hout⟩ := seen
  · cases hout
  · let req := request p pk (encode n).val
    change (do
      let ⟨reg, out⟩ ← readRegisteredBbsEphOutput base req env wire
      let layout := reg.native.layout.layout
      pure (canonicalAcceptedView (bbsEphDevicePort reg.native) out out.bbs.statement.domain
        (layout.indexes ∘ layout.position))) = some view at hout
    obtain ⟨⟨reg, out⟩, selected, hView⟩ := Option.bind_eq_some_iff.mp hout
    cases Option.some.inj hView
    obtain ⟨statement, holder, message, _, _⟩ := (registeredBbsEph_signingFrame selected (sameNonce p pk n)).2.2
    exact ⟨statement, holder, message⟩

/-- The retained successful root read directly supplies the device root's
source before any auxiliary route reads it. -/
theorem loggedDeviceRoot_from_rooted {PK Nonce : Type}
    (base : BbsEphRequest limbs N L) (encode : Nonce → AnnexVerifierNonce)
    (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (sameNonce : ∀ p pk n, (request p pk (encode n).val).nonce = (encode n).val)
    (p : Profile) (pk : PK) (n : Nonce) (wire : ByteArray) (tail : ByteArray → Option DeviceBindingTailBytes)
    (obs : Search.Observation BlsG1 L limbs) (root : BindingDigest) (before after : List PrefixHashRead)
    (seen : ((obs, some root), after) ∈ support (recordPrefixFrom (runReader (Search.rootedRead
      (fun p pk n wire => registeredMode1Reader base request full p pk (encode n).val wire)
      p pk n tail wire)) before)) :
    ∃ source : LoggedDeviceRoot (encode n) after,
      source.root = root ∧ ∃ statement holder, source.message = deviceMessageAddress statement (encode n).val holder := by
  let reader : Mode1Reader PK Nonce BlsG1 L limbs :=
    fun p pk n wire => registeredMode1Reader base request full p pk (encode n).val wire
  obtain ⟨acc, tailBytes, older, _, _, _, success, rfl⟩ :=
    rootedRead_recorded_source reader p pk n tail wire before after obs root seen
  obtain ⟨statement, holder, frame⟩ := registeredReader_messageFrame base encode request full sameNonce p pk n wire acc.view success
  obtain ⟨fits, distinct⟩ := registeredMode1Reader_keepsNonce base encode request full sameNonce p pk n wire acc.view success
  refine ⟨⟨acc.view.target.message, tailBytes, acc.digest, root, fits acc.digest, ?_, ?_⟩, rfl, statement, holder, frame⟩
  · change PrefixHashRead.shaAt acc.view.target.message (_ :: _ :: older) = some acc.digest
    simp [PrefixHashRead.shaAt, distinct]
  · change PrefixHashRead.shaAt (bindingAddress acc.digest tailBytes) (_ :: _ :: older) = some root
    simp [PrefixHashRead.shaAt]

/-- The exact BBS seed lookup made by physical route selection supplies the
logged pin. The raw payload belongs to this selected registered proof. -/
theorem bbsLoggedPin_from_selected {request : AnnexPresentationRequest}
    (reg : AnnexRequestRegistration base request) (out : BbsEphOutput reg.native)
    (nonce : AnnexVerifierNonce) (sameNonce : request.nonce = nonce.val)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (prior older after : List PrefixHashRead) (seed d : BindingDigest)
    (seen : (seed,after) ∈ support (recordPrefixFrom (auxiliarySeedRead (bytes out.bbs.challengePayload) bbsTag) older))
    (pinned : PrefixHashRead.bbsFirstAt prior seed = some d) : LoggedPrefixPin base nonce prior after := by
  refine .bbs (bytes out.bbs.challengePayload) seed d
    (registeredBbsB0FitsNonce reg nonce sameNonce out seed pairing bp2) ?_ pinned
  rw [auxiliarySeedRead_recorded _ _ _ _ _ seen]
  change PrefixHashRead.shaAt (b0Key (bytes out.bbs.challengePayload) bbsTag) (_ :: older) = some seed
  simp [PrefixHashRead.shaAt]

/-- Appending the one seed query retains the actual logged device root.
The canonical signing message and outer frame cannot be a B0 preimage. -/
def LoggedDeviceRoot.afterSeed {nonce : AnnexVerifierNonce} {older : List PrefixHashRead}
    (source : LoggedDeviceRoot nonce older) (statement holder payload dst : ByteArray)
    (frame : source.message = deviceMessageAddress statement nonce.val holder)
    (seed : BindingDigest) : LoggedDeviceRoot nonce (.sha (b0Key payload dst) seed :: older) := by
  refine ⟨source.message, source.tail, source.inner, source.root, source.nonceAddress, ?_, ?_⟩
  · have distinct : source.message ≠ b0Key payload dst := by
      rw [frame]
      exact deviceMessageAddress_ne_b0 _ _ _ _ _
    change PrefixHashRead.shaAt source.message (.sha (b0Key payload dst) seed :: older) = some source.inner
    have same : PrefixHashRead.shaAt source.message older = some source.inner := source.messageRead
    simpa [PrefixHashRead.shaAt, distinct] using same
  · have distinct := bindingAddress_ne_b0 source.inner source.tail payload dst
    change PrefixHashRead.shaAt (bindingAddress source.inner source.tail)
      (.sha (b0Key payload dst) seed :: older) = some source.root
    have same : PrefixHashRead.shaAt (bindingAddress source.inner source.tail) older = some source.root := source.bindingRead
    simpa [PrefixHashRead.shaAt, distinct] using same

/-- The field first-block pin at the seed actually returned by the one
query preceding route selection. `tag = 1` is link and `tag = 2` is PA. -/
theorem fieldLoggedPin_from_seed {nonce : AnnexVerifierNonce}
    (prior older after : List PrefixHashRead) (source : LoggedDeviceRoot nonce older)
    (statement holder : ByteArray) (frame : source.message = deviceMessageAddress statement nonce.val holder)
    (tag : Fin 3) (round : SMRound) (seed d : BindingDigest)
    (seen : (seed,after) ∈ support (recordPrefixFrom
      (auxiliarySeedRead (prefixFieldPayload tag round source.root) (deviceFieldDST tag)) older))
    (pinned : PrefixHashRead.shaAt (blockKey seed.val 1 (deviceFieldDST tag)) prior = some d) :
    LoggedPrefixPin base nonce prior after := by
  have recorded := auxiliarySeedRead_recorded _ _ _ _ _ seen
  subst after
  refine .field (source.afterSeed statement holder (prefixFieldPayload tag round source.root) (deviceFieldDST tag)
    frame seed) tag round seed d ?_ pinned
  change PrefixHashRead.shaAt (b0Key (prefixFieldPayload tag round source.root) (deviceFieldDST tag))
    (.sha (b0Key (prefixFieldPayload tag round source.root) (deviceFieldDST tag)) seed :: older) = some seed
  simp [PrefixHashRead.shaAt]

end DeviceBinding.AnonymousEnrollment
