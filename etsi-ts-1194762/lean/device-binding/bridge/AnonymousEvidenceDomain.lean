-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import CommonEvidenceReplay
import ConfiguredStagedSourceReader

/-! The anonymous game fixes its issuer domain before reading a presentation.
A successful common evidence projection computes the domain from the current
SHA table. Compare the decoded natural number with the installed word to link
the two. Arbitrary public tables need not give the same issuer domain. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

open AcceptedTranscript SharedShaXmd Socket OracleComp
set_option maxRecDepth 10000
set_option maxHeartbeats 320000

namespace CommonEvidence
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable {limbs count L : Nat} {profile : Profile} {Nonce K : Type}
variable {base : BbsEphRequest limbs count L} {template : AnnexPresentationRequest}
variable {family : ConfiguredRawFamily base template Nonce K GT}
variable {configs : List FullEnvelopeCredentialConfig} {issuer : BlsG2}
variable {binding : family.OriginalSourceBinding (profile := profile) configs
  (primitives base family.pairing family.bp2 issuer)}
variable {pk : family.issuerModel.PK} {n : Nonce} {raw : DecoratedWire}
variable {table : ByteArray → BindingDigest} {shake : ByteArray → Prefix128}
variable {bls : Value → Option BlsG1} {message : ByteArray}

omit [DecidableEq GT] in
/-- The checked source domain uses the registered issuer wire, ordered
generators and full credential header on the current table. -/
theorem Checked.domain_eq (c : Checked bls binding pk n raw table shake message) :
    c.ev.bbs.domain = bbsScalarView
      (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag)) :=
  c.domain.trans (binding.bbs.sourceDomain_eq _ _ rfl table)

/-- As in `check`, use one projection for the original target. The last
guard checks the registered domain as a natural number, without reducing
a possibly noncanonical setup value modulo the scalar order. -/
noncomputable def checkWithDomain (bls : Value → Option BlsG1)
    (binding : family.OriginalSourceBinding (profile := profile) configs
      (primitives base family.pairing family.bp2 issuer))
    (pk : family.issuerModel.PK) (n : Nonce) (raw : DecoratedWire)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp VerifierReads (Option ByteArray)) (input : Input) (domain : Nat) : Option ByteArray :=
  input.record.readOriginalTarget.bind fun target =>
    if input.covers (verifierReadAlists (verifierReadTrace table shake P)) &&
        (project bls binding pk n raw table shake target input).any
          (fun c => decide (c.ev.bbs.domain = domain)) then some target else none

variable {P : OracleComp VerifierReads (Option ByteArray)} {input : Input} {domain : Nat}

/-- In the registered game the caller also supplies `installed` for this
same domain. Only the accepted read needs to pass the extra comparison. -/
theorem checkWithDomain_source
    (ok : checkWithDomain bls binding pk n raw table shake P input domain = some message) :
    domain = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag)) ∧
    input.record.readOriginalTarget = some message ∧
    (∃ joint, input.tables = some joint ∧
      replayVerifierReadAlists joint P = some (evalVerifierReads table shake P)) ∧
    Nonempty (OriginalAcceptedSource binding pk n raw table shake message) := by
  obtain ⟨target, ht, out⟩ := Option.bind_eq_some_iff.mp ok
  split at out
  · rename_i pass
    cases Option.some.inj out
    obtain ⟨covers, projected⟩ := Bool.and_eq_true_iff.mp pass
    cases hp : project bls binding pk n raw table shake message input <;> rw [hp] at projected
    case none => contradiction
    case some c =>
      have compared : c.ev.bbs.domain = domain := of_decide_eq_true projected
      exact ⟨compared.symm.trans c.domain_eq, ht, input.covers_replay P table shake covers, ⟨c.toSource⟩⟩
  · contradiction

/-- The SHA replies in the verifier log have the same 32-byte encoding
used in an XMD block address. -/
private theorem sha_octets (v : Nat) : (be 32 v).data.toList = frameUint 32 v := by
  have h := blockKey_octets v 1 issuerDomainTag
  change octets ((be 32 v).push 1 ++ issuerDomainTag.push (UInt8.ofNat issuerDomainTag.size)) = _ at h
  simp only [octets, ByteArray.data_append, ByteArray.push, Array.toList_append, Array.toList_push,
    List.append_assoc] at h
  exact List.append_cancel_right h

private theorem repliesMatch_lookup {joint trace : VerifierReplyAlist} (passed : repliesMatch joint trace = true)
    (key reply : Octets) (member : (key,reply) ∈ trace) : joint.lookup key = some reply := by
  have check := List.all_eq_true.mp passed (key,reply) member
  exact of_decide_eq_true check

/-- Recompute the issuer domain from the exported first-match SHA cells,
with no access to the total SHA function. -/
def Input.issuerDomain (input : Input) (base : BbsEphRequest limbs count L) : Option Nat := do
  let joint ← input.tables
  let word ← sourceXmdWordAt joint (bytes (configuredDomainPayload base)) issuerDomainTag
  pure (word % blsOrder)

/-- Coverage of a trace containing the three actual XMD reads suffices
for the retained domain. This uses the dependent address of each block
and does not require the entire public table to be exported. -/
theorem Input.covers_issuerDomain {trace : VerifierReads.QueryLog}
    (covered : input.covers (verifierReadAlists trace) = true)
    (acquired : fixedSourceXmdReadTrace table (bytes (configuredDomainPayload base)) issuerDomainTag ⊆ trace) :
    input.issuerDomain base = some (bbsScalarView
      (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag))) := by
  unfold covers at covered
  cases h : input.tables with
  | none => simp [h] at covered
  | some joint =>
    rw [h] at covered
    have exactCell (k : ByteArray) (seen : ⟨.inl k, table k⟩ ∈ trace) :
        joint.sha.lookup (octets k) = some (frameUint 32 (table k).val) := by
      rw [← sha_octets]
      have member : (octets k, (be 32 (table k).val).data.toList) ∈ (verifierReadAlists trace).sha :=
        List.mem_filterMap.mpr ⟨⟨.inl k, table k⟩, seen, rfl⟩
      exact repliesMatch_lookup (Bool.and_eq_true_iff.mp covered).1 _ _ member
    have width : issuerDomainTag.size ≤ 255 := by decide
    simp only [fixedSourceXmdReadTrace, ite_eq_right (Nat.not_lt.mpr width)] at acquired
    have expanded := sourceXmdWordAt_eq_fixedExpand joint table (bytes (configuredDomainPayload base))
      issuerDomainTag width (exactCell _ (acquired List.mem_cons_self))
        (exactCell _ (acquired (List.mem_cons_of_mem _ List.mem_cons_self)))
        (exactCell _ (acquired (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    simp only [issuerDomain, h, Option.bind_eq_bind, Option.bind_some, expanded]
    rfl

/-- A successful common projection passes the extra guard if the retained
cells reproduce the installed word and the original verifier acquired
this XMD trace. Neither condition follows from acceptance in isolation. -/
theorem checkWithDomain_of_retained
    (ok : check bls binding pk n raw table shake P input = some message)
    (acquired : fixedSourceXmdReadTrace table (bytes (configuredDomainPayload base)) issuerDomainTag ⊆
      verifierReadTrace table shake P)
    (retained : input.issuerDomain base = some domain) :
    checkWithDomain bls binding pk n raw table shake P input domain = some message := by
  obtain ⟨target, ht, out⟩ := Option.bind_eq_some_iff.mp ok
  split at out
  · rename_i pass
    cases Option.some.inj out
    obtain ⟨covers, projected⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨c, hp⟩ := Option.isSome_iff_exists.mp projected
    have same := Option.some.inj ((Input.covers_issuerDomain covers acquired).symm.trans retained)
    have compared := c.domain_eq.trans same
    simp [checkWithDomain, ht, covers, hp, compared]
  · contradiction

end CommonEvidence
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves
