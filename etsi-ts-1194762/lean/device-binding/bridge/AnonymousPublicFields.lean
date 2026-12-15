-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousComponentAccountability
import PublicFieldConstructor
import DeviceBinding.AnonymousRegisteredIssuerPhysicalPrefixGame

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace JointRegistration

open Signing.ReplayAuxiliary ENNReal
set_option exponentiation.threshold 1024
namespace Deployment
variable {L limbs N honest controlled : Nat} {Nonce State GT : Type}
  [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT] {root : BbsEphRequest limbs N L}
variable (d : Deployment root Nonce GT) (ports : PortsFor d) (p : Profile)

abbrev FieldProgram := Parameters → Profile → Octets → ByteArray → ByteArray →
  OracleComp VerifierReads (Option PublicFields.Result)

/-- An instantiation of the existing deployment port. Finishing with the
original target does not issue another query or acquire a second cache. -/
def withFields (reader : FieldProgram) : PortsFor d :=
  {ports with read := fun t mode key nonce wire =>
      Option.map PublicFields.Result.target <$> reader t mode key nonce wire}

theorem field_reads (R : OracleComp VerifierReads (Option PublicFields.Result))
    (H : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) :
    let P := Option.map PublicFields.Result.target <$> R
    evalVerifierReads H sh P = (evalVerifierReads H sh R).map PublicFields.Result.target ∧
    verifierReadTrace H sh P = verifierReadTrace H sh R := by
  intro P
  constructor
  · simp only [P, evalVerifierReads, simulateQ_map]; rfl
  · unfold P verifierReadTrace
    rw [← bind_pure_comp, tableQueryLog_bind]
    simp

variable (reader : FieldProgram) (encode : Value → Value)
variable (bls : Value → Option BlsG1)
local notation "actual" => (withFields d ports reader)

/-- The remaining interpretation concerns only values from the actual
field-returning reader. The original source selection and operands still
have to be related to the execution of the two source components. -/
def FieldSemantics (t : Parameters) : Prop :=
  ∀ n H sh wire (out : BbsEphOutput ((d.registration t).atNonce (d.encode n)).native),
    t = atTable root H → out.presentation = wire →
    evalVerifierReads H sh (fullEnvelope (d.spec t) ports.configs ports.plan
      (fun mode (pk : ConfiguredBbsPublicKey ((d.spec t).issuerSetup d.bp2)) => (actual).read t mode pk.wire)
      p (d.publicAt t) (d.encode n).val wire) = some out.envelope →
    ∃ binding : (d.family t ports ⟨d.encode n,out⟩).OriginalSourceBinding
      (profile := p) ports.configs (primitives (d.spec t) d.pairing d.bp2 root.issuer),
      ∀ r, evalVerifierReads H sh (reader t p (d.publicAt t).wire (d.encode n).val wire) = some r →
        ∃ c : Components bls binding n (wire,publishedRowsAt ports.plan H sh wire) H sh r.target,
          c.selection.rows.envelope = r.envelope ∧
          c.bbs.component = PublicFields.wire encode r.bbs r.eph ∧ c.eph.component = r.eph

/-- The actual raw alist on the full trace has exactly the checked
record, including the portable BBS columns and original EPH row. -/
theorem literal_checked (t : Parameters) (H : ByteArray → BindingDigest)
    (same : t = atTable root H) (sh : ByteArray → Prefix128) (n : Nonce)
    (wire : ByteArray) (out : BbsEphOutput ((d.registration t).atNonce (d.encode n)).native)
    {binding : (d.family t ports ⟨d.encode n,out⟩).OriginalSourceBinding
      (profile := p) ports.configs (primitives (d.spec t) d.pairing d.bp2 root.issuer)}
    (r : PublicFields.Result)
    (returned : evalVerifierReads H sh (reader t p (d.publicAt t).wire (d.encode n).val wire) = some r)
    (parts : Components bls binding n (wire,publishedRowsAt ports.plan H sh wire) H sh r.target)
    (env : parts.selection.rows.envelope = r.envelope)
    (bbs : parts.bbs.component = PublicFields.wire encode r.bbs r.eph)
    (eph : parts.eph.component = r.eph) :
    let R := reader t p (d.publicAt t).wire (d.encode n).val wire
    let P := (actual).read t p (d.publicAt t).wire (d.encode n).val wire
    let rows := verifierReadAlists (verifierReadTrace H sh R)
    let record := PublicFields.emit wire (d.encode n).val (d.spec t).scope.context
      (d.spec t).layout.credentialIndex (d.spec t).layout.pluginIndex rows (some r)
    let input : Input := ⟨Staged.commonFields (PublicFields.portable encode) record,
        AuxiliaryLists.put parts.eph.fields.val⟩
    evalVerifierReads H sh P = some r.target ∧ input.tables = some rows ∧
    checkWithDomain bls binding (d.publicAt t) n (wire,publishedRowsAt ports.plan H sh wire)
      H sh P input t.domain.val = some r.target := by
  intro R P rows record input
  have law := field_reads R H sh
  refine ⟨law.1.trans (by rw [returned]; rfl), ?_⟩
  have trace : verifierReadAlists (verifierReadTrace H sh P) = rows :=
    congrArg verifierReadAlists law.2
  have eq : (parts.eph.exported rows).input = input := by
    unfold EphFacts.exported
    rw [parts.target, env, bbs, eph]
    rfl
  have checked := d.components_domain actual p t H same sh n wire out parts
  dsimp only at checked
  rw [trace] at checked
  rw [← eq]
  exact checked

theorem projects_of_fields (t : Parameters)
    (given : d.FieldSemantics ports p reader encode bls t) :
    d.Projects t actual p := by
  intro n H sh wire out same bytesEq read
  obtain ⟨binding, parts⟩ := given n H sh wire out same bytesEq read
  refine ⟨binding, ?_⟩
  intro msg hit
  let R := reader t p (d.publicAt t).wire (d.encode n).val wire
  have m := (field_reads R H sh).1.symm.trans hit
  obtain ⟨r, hr, hm⟩ := Option.map_eq_some_iff.mp m
  subst msg
  obtain ⟨c, env, b, e⟩ := parts r hr
  have checked := d.literal_checked ports p reader encode bls t H same sh n wire out
    r hr c env b e
  exact (checkWithDomain_source checked.2.2).2.2.2

end Deployment
end JointRegistration
end
end DeviceBinding.AnonymousEnrollment.Search.Runtime
