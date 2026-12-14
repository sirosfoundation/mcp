-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import CommonEvidenceCheck
import CommonEvidenceSelection
import DeviceBinding.VerifierReadTrace

/-! Check first-match retained reply tables against the actual query log.
The two alists use their respective SHA and SHAKE byte orders. A missing
or shadowed reply fails the check. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

open AcceptedTranscript SharedShaXmd Socket
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

namespace CommonEvidence
open OracleComp

def readCells : Value → Option VerifierReplyAlist
  | .nil => some []
  | .cons (.cons address answer) rest => do
    let a ← address.readOctets
    let b ← answer.readOctets
    let t ← readCells rest
    return (a,b) :: t
  | _ => none

def Input.tables (input : Input) : Option VerifierReadAlists := do
  let sha ← (input.record.field ":sha-cells").bind readCells
  let shake ← (input.record.field ":shake-cells").bind readCells
  return ⟨sha,shake⟩

def repliesMatch (joint trace : VerifierReplyAlist) : Bool :=
  trace.all fun row => decide (joint.lookup row.1 = some row.2)

private theorem lookup_mem {trace : VerifierReplyAlist} {key reply : Octets}
    (hit : trace.lookup key = some reply) : (key,reply) ∈ trace := by
  induction trace with
  | nil => simp at hit
  | cons row rest ih =>
    rcases row with ⟨a,b⟩
    by_cases h : key = a
    · subst a
      simp at hit
      simp [hit]
    · have h' : (key == a) = false := by simpa using h
      simp [List.lookup, h'] at hit
      exact List.mem_cons_of_mem _ (ih hit)

theorem repliesMatch_sound {joint trace : VerifierReplyAlist} (passed : repliesMatch joint trace = true)
    (key reply : Octets) (hit : trace.lookup key = some reply) :
    joint.lookup key = some reply :=
  of_decide_eq_true (List.all_eq_true.mp passed (key,reply) (lookup_mem hit))

def Input.covers (input : Input) (trace : VerifierReadAlists) : Bool :=
  match input.tables with
  | none => false
  | some joint => repliesMatch joint.sha trace.sha && repliesMatch joint.shake trace.shake

theorem Input.covers_replay (input : Input) {A : Type} (P : OracleComp VerifierReads A)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (ok : input.covers (verifierReadAlists (verifierReadTrace sha shake P)) = true) :
    ∃ joint, input.tables = some joint ∧
      replayVerifierReadAlists joint P = some (evalVerifierReads sha shake P) := by
  unfold covers at ok
  cases h : input.tables with
  | none => simp [h] at ok
  | some joint =>
    rw [h] at ok
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨joint, rfl, replayVerifierReadAlists_trace_of_extends sha shake P joint
      ⟨repliesMatch_sound left, repliesMatch_sound right⟩⟩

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

/-- Only an ACL2 value and untrusted field lists accompany the original
presentation. Rebuild the envelope, derive the selected positions and
check the original CD5 and EPH proof operands under that registration. -/
noncomputable def project (bls : Value → Option BlsG1)
    (binding : family.OriginalSourceBinding (profile := profile) configs
      (primitives base family.pairing family.bp2 issuer))
    (pk : family.issuerModel.PK) (n : Nonce) (raw : DecoratedWire)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (message : ByteArray) (input : Input) : Option (Checked bls binding pk n raw table shake message) :=
  match built : buildFullEnvelope base.scope.context configs base.scope.pluginIds raw.1 raw.2 with
  | none => none
  | some _ =>
    let selection := Classical.choice (selection_of_build family n binding.scope (raw := raw) built)
    inspect bls binding pk n raw table shake message selection input

/-- An accepted target is read from the record itself. Each retained reply
used by the original verifier must agree, including at repeated addresses. -/
noncomputable def check (bls : Value → Option BlsG1)
    (binding : family.OriginalSourceBinding (profile := profile) configs
      (primitives base family.pairing family.bp2 issuer))
    (pk : family.issuerModel.PK) (n : Nonce) (raw : DecoratedWire)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp VerifierReads (Option ByteArray)) (input : Input) : Option ByteArray :=
  input.record.readOriginalTarget.bind fun target =>
    if input.covers (verifierReadAlists (verifierReadTrace table shake P)) &&
        (project bls binding pk n raw table shake target input).isSome then some target else none

theorem check_source {P : OracleComp VerifierReads (Option ByteArray)} {input : Input}
    (ok : check bls binding pk n raw table shake P input = some message) :
    input.record.readOriginalTarget = some message ∧
    (∃ joint, input.tables = some joint ∧
      replayVerifierReadAlists joint P = some (evalVerifierReads table shake P)) ∧
    Nonempty (OriginalAcceptedSource binding pk n raw table shake message) := by
  obtain ⟨target, ht, out⟩ := Option.bind_eq_some_iff.mp ok
  split at out
  · rename_i pass
    cases Option.some.inj out
    obtain ⟨covers, projected⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨c, _⟩ := Option.isSome_iff_exists.mp projected
    exact ⟨ht, input.covers_replay P table shake covers, ⟨c.toSource⟩⟩
  · contradiction

end CommonEvidence
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves
