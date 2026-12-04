-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DecoratedDisclosureReader

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {State Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)

private def decoratedRequest (n : Nonce) : BbsEphRequest limbs coreCount L :=
  (family.registration.atNonce (family.nonce n)).native

/-- Only the success branch carries a per-output disclosure map. The
    original seed supplies total projections for failed readers. -/
abbrev DecoratedDecoded (positions : DisclosurePositions) (n : Nonce) :=
  BbsEphOutput (family.decoratedRequest n) ⊕ ((raw : DecoratedRawPresentation) × DecoratedBbsEphRead (family.decoratedRequest n) positions raw)

private def decoratedBbs (positions : DisclosurePositions) (n : Nonce) :
    family.DecoratedDecoded positions n → BbsVerifierInput
  | .inl original => original.bbs
  | .inr decorated => decorated.2.output.bbs

private def decoratedDevice (positions : DisclosurePositions) (n : Nonce) :
    CanonicalDevicePort (family.decoratedRequest n).codec (family.DecoratedDecoded positions n) where
  statement := fun
    | .inl original => original.retained.retained.2.statement
    | .inr decorated => decorated.2.output.retained.retained.2.statement
  first := fun
    | .inl original => original.retained.retained.2.wire.first
    | .inr decorated => decorated.2.output.retained.retained.2.wire.first
  response := fun
    | .inl original => original.retained.retained.2.wire.responses
    | .inr decorated => decorated.2.output.retained.retained.2.wire.responses

/-- The selected ports read the actual decorated BBS statement and
    original EPH wire. The issuer, generator set and extraction
    semantics are the configured ones. -/
noncomputable def decoratedDecodedVerifier (positions : DisclosurePositions) (n : Nonce) :
    PreNonceVerifier BlsG1 TomPoint (family.DecoratedDecoded positions n) limbs coreCount L base.transfer
      family.issuerModel base.pedersen := by
  let r := family.decoratedRequest n
  let original := family.decoded n
  let aux := original.onRaw (fun _ : family.DecoratedDecoded positions n => family.fallback n)
  let corePort := bbsScalarVerifierPort r.bbsPortRequest r.width (r.pairingData family.pairing family.bp2)
    (fun o => BbsPortStatement.ofNative L coreCount (family.decoratedBbs positions n o).statement)
    (fun o => (family.decoratedBbs positions n o).proof)
  let ports : Fin 3 → ScalarVerifierPort (family.DecoratedDecoded positions n) :=
    Fin.cases corePort (fun i => aux.scalar i.succ)
  exact {
    codec := r.codec
    device := family.decoratedDevice positions n
    scalar := ports
    core := ⟨original.core.sg, original.core.commitments, original.core.committedIndexes, original.core.disclosed,
      original.core.domain, original.core.pk, original.core.extract, original.core.sound⟩
    plugins := fun i => by simpa only [ports, Fin.cases_succ] using aux.plugins i
    ok := fun _ => true }

def readDecoratedRaw (positions : DisclosurePositions) (n : Nonce) (raw : DecoratedRawPresentation) :
    Option (family.DecoratedDecoded positions n) :=
  (readDecoratedBbsEphOutput (family.decoratedRequest n) positions raw).map (fun out => .inr ⟨raw, out⟩)

/-- Use the checked partial read, with rejection independent of any
    projection from the total fallback. -/
noncomputable def decoratedVerifier (positions : DisclosurePositions) (n : Nonce) :
    PreNonceVerifier BlsG1 TomPoint DecoratedRawPresentation limbs coreCount L base.transfer
      family.issuerModel base.pedersen :=
  (family.decoratedDecodedVerifier positions n).onRawOrReject (family.readDecoratedRaw positions n)
    (.inl (family.fallback n))

noncomputable def decoratedParsed (positions : DisclosurePositions) (n : Nonce) :
    ParsedBindingTail base.pedersen (family.decoratedVerifier positions n) :=
  let v := family.decoratedDecodedVerifier positions n
  let parsed : ParsedBindingTail base.pedersen v :=
    { tail := fun o => (wireTail_digest_preimage (v.codec.first_decodes (v.device.first o))).exists.choose
      sameBytes := fun o => (wireTail_digest_preimage (v.codec.first_decodes (v.device.first o))).exists.choose_spec }
  parsed.onRawOrReject (family.readDecoratedRaw positions n) (.inl (family.fallback n))

theorem decoratedGenerators (positions : DisclosurePositions) (n : Nonce) :
    (family.decoratedVerifier positions n).core.sg = base.generators := rfl

theorem decoratedDomOK (positions : DisclosurePositions) (n : Nonce) (raw : DecoratedRawPresentation) :
    let v := family.decoratedVerifier positions n
    v.core.domain ((v.scalar 0).statement raw) = family.issuerModel.dom (v.core.pk ((v.scalar 0).statement raw)) := by
  let seed := family.fallback n
  let chosen := (family.readDecoratedRaw positions n raw).getD (.inl seed)
  change (family.decoratedBbs positions n chosen).statement.domain = seed.bbs.statement.domain
  cases chosen with
  | inl out => exact Option.some.inj (out.configuredDomainReply.symm.trans seed.configuredDomainReply)
  | inr out => exact Option.some.inj (out.2.output.configuredDomainReply.symm.trans seed.configuredDomainReply)

theorem decoratedCoreDecoded (positions : DisclosurePositions) (n : Nonce) (raw : DecoratedRawPresentation) :
    let v := family.decoratedVerifier positions n
    v.core.commitments ((v.scalar 0).statement raw) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement raw)).coreCommitments := by
  let seed := family.fallback n
  let chosen := (family.readDecoratedRaw positions n raw).getD (.inl seed)
  let r := family.decoratedRequest n
  change List.ofFn (BbsPortStatement.ofNative L coreCount (family.decoratedBbs positions n chosen).statement).commitments =
    List.ofFn (DeviceCanonicalCodecs.Stmt.decoded r.codec ((family.decoratedDevice positions n).statement chosen)).coreCommitments
  cases chosen with
  | inl out =>
    exact (congrArg Agm.Bbs.Stmt.C (readBbsVerifierInput_fitsPort out.bbsRead).2).trans
      (readBbsVerifierInput_commitmentPoints out.bbsRead).symm
  | inr out =>
    exact (congrArg Agm.Bbs.Stmt.C (readBbsVerifierInput_fitsPort out.2.output.bbsRead).2).trans
      (readBbsVerifierInput_commitmentPoints out.2.output.bbsRead).symm

theorem decoratedPositions (positions : DisclosurePositions) (n : Nonce) (raw : DecoratedRawPresentation) :
    let v := family.decoratedVerifier positions n
    ∃ len : (v.core.committedIndexes ((v.scalar 0).statement raw)).length = coreCount,
      ∀ j, (v.core.committedIndexes ((v.scalar 0).statement raw))[(v.codec.request.corePosition j).val]'
        (by simpa only [len] using (v.codec.request.corePosition j).isLt) = base.layout.layout.limbsSignedIndex j := by
  refine ⟨List.length_ofFn, ?_⟩
  intro j
  change (List.ofFn base.layout.layout.indexes)[(base.layout.layout.position j).val]'(by simp) =
    base.layout.layout.limbsSignedIndex j
  simpa only [List.getElem_ofFn] using base.layout.layout.atPosition j

/-- The selected message still has the registered nonce and holder
    framing after the per-output disclosure map is installed. -/
theorem decoratedFramed (positions : DisclosurePositions) (n : Nonce) (raw : DecoratedRawPresentation) :
    ∃ s m hn, innerMessage base.pedersen (family.decoratedVerifier positions n) raw =
      deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size := by
  let registration := family.registration.atNonce (family.nonce n)
  let seed := family.fallback n
  let chosen := (family.readDecoratedRaw positions n raw).getD (.inl seed)
  change ∃ s m hn, ((family.decoratedDevice positions n).statement chosen).val =
    deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size
  have message_frame {r : BbsEphRequest limbs coreCount L} (out : BbsEphOutput r)
      (nonceWidth : 16 ≤ r.nonce.size) :
      ∃ s m hn, out.retained.retained.2.statement.val =
        deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size := by
    obtain ⟨eph, _, frame⟩ := out.originalMessageFrame
    obtain ⟨s, message, holder⟩ := frameDeviceMessage_signingAddress frame
    refine ⟨s, r.nonce, bytes eph.holderNonce, ?_, nonceWidth, Nat.le_of_eq holder.symm⟩
    have frameMessage : (signingTarget (bbsEphDevicePort r) out).message =
        annexSigningMessageAddress s r.nonce (bytes eph.holderNonce) := by
      simpa only [annexDeviceMessageFields, bytes_octets] using message
    exact frameMessage
  cases chosen with
  | inl out => exact message_frame out registration.native_bounds.2.2.1
  | inr out => exact message_frame out.2.output registration.native_bounds.2.2.1

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.decoratedDomOK
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.decoratedCoreDecoded
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.decoratedPositions
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.decoratedFramed
