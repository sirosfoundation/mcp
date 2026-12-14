-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StagedEvidenceReadback

/-! The registered single-enrollment game on the actual staged reader.
The external interface supplies the representation of the ordinary
source result and local primitive operations on the reached cells. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily
namespace FixedSchemaRawSetup

open OracleComp OracleSpec SharedShaXmd ShakeFork Socket AcceptedTranscript
open RegisteredCurves RegisteredCurves.CommonEvidence

set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {setup : SchemaRegistrationInput base template}
variable {State Nonce GT : Type}
variable [AddCommGroup GT] [Module BLSScalar GT]

abbrev OrdinaryEmitter :=
  AnnexPresentationRequest → ByteArray → VerifierReadAlists → Acl2ExportValue

variable (fixed : FixedSchemaRawSetup setup Nonce GT)
variable (attrs : List RegisteredSourceDeviceAttribute) (emitFields : OrdinaryEmitter)

/-- The literal original alist at the request, nonce and byte tables
reached by the registered read. -/
noncomputable def registeredEmission (d : BindingDigest) (a : Nat) (n : Nonce) (input : ByteArray)
    (sha : ByteArray → BindingDigest) (xof : ByteArray → Prefix128) : Acl2ExportValue :=
  let run := fixed.registeredStagedProgram attrs emitFields d a n input
  emitFields ((setup.withDigest d).request.atNonce (fixed.nonce n)) input (run.fixedAcquire sha xof)

theorem registeredEmission_finish (d : BindingDigest) (a : Nat) (n : Nonce) (input : ByteArray)
    (sha : ByteArray → BindingDigest) (xof : ByteArray → Prefix128) (out : DecodedOriginalExport)
    (finished : let run := fixed.registeredStagedProgram attrs emitFields d a n input
      run.finish (run.fixedAcquire sha xof) = some out) :
    out.fields = fixed.registeredEmission attrs emitFields d a n input sha xof ∧
    evalVerifierReads sha xof ((fixed.registeredStagedProgram attrs emitFields d a n input).readTarget
      DecodedOriginalExport.target) = some out.target := by
  have read : DecodedOriginalExport.read (fixed.registeredEmission attrs emitFields d a n input sha xof) =
      some out := finished
  obtain ⟨record, target⟩ := Staged.finish_fields read
  exact ⟨record, (fixed.registeredStagedProgram_target_eval attrs emitFields d a n input sha xof).trans target⟩

def stagedWire (base : BbsEphRequest limbs coreCount L) (input : ByteArray)
    (sha : ByteArray → BindingDigest) (xof : ByteArray → Prefix128) : DecoratedWire :=
  (input, publishedRowsAt (fun bytes =>
    (fullEnvelopePlan [registeredSourceCredentialConfig base] base.scope.pluginIds bytes).getD [])
    sha xof input)

variable [DecidableEq GT]
variable (issuer : BlsG2)
variable (binding : (fixed.family 0 0).OriginalSourceBinding
  (profile := profile) [registeredSourceCredentialConfig base]
  (primitives base fixed.pairing fixed.bp2 issuer))

/-- The remaining external interpretation is uniform in the reached
world. It gives the ordinary return shape (including :invalid), field
projection, byte framing and primitive facts of that particular call.
Neither an acceptance implication nor a reference to check occurs here. -/
def OrdinaryRepresentation (bls : Value → Option BlsG1) (portable : Value → Value) :=
  ∀ d a (n : Nonce) (sha : ByteArray → BindingDigest) (xof : ByteArray → Prefix128)
    (input : ByteArray),
    sha setup.address = d →
    a = bbsScalarView (toFieldWord (fixedExpand sha
      (bytes (configuredDomainPayload (setup.withDigest d).requestBase)) issuerDomainTag)) →
    Staged.Image bls portable (fixed.sourceBinding binding d a)
      n (stagedWire base input sha xof) sha xof
      (fixed.registeredStagedProgram attrs emitFields d a n input)
      (fixed.registeredEmission attrs emitFields d a n input sha xof)

variable {bls : Value → Option BlsG1} {portable : Value → Value}

/-- No user-supplied export witness is selected. Evaluate the original
staged target and recover the original record at the very same call. -/
theorem registeredEmission_checked
    (image : fixed.OrdinaryRepresentation attrs emitFields issuer binding bls portable)
    (d : BindingDigest) (a : Nat) (k : Unit) (n : Nonce) (input : ByteArray)
    (sha : ByteArray → BindingDigest) (xof : ByteArray → Prefix128)
    (hit : sha setup.address = d)
    (provisioned : a = bbsScalarView (toFieldWord (fixedExpand sha
      (bytes (configuredDomainPayload (setup.withDigest d).requestBase)) issuerDomainTag)))
    (target : ByteArray)
    (finished : evalVerifierReads sha xof ((fixed.registeredStagedProgram attrs emitFields d a n input).readTarget
      DecodedOriginalExport.target) = some target) :
    let run := fixed.registeredStagedProgram attrs emitFields d a n input
    let emitted := fixed.registeredEmission attrs emitFields d a n input sha xof
    let read : emitted.readOriginalTarget = some target :=
      (fixed.registeredStagedProgram_target_eval attrs emitFields d a n input sha xof).symm.trans finished
    let checkedInput : Input :=
      ⟨Staged.commonFields portable emitted, (image d a n sha xof input hit provisioned).hints read⟩
    checkedInput.tables = some (Staged.joint sha xof run) ∧
    replayVerifierReadAlists (Staged.joint sha xof run) (run.readTarget DecodedOriginalExport.target) =
      some (some target) ∧
    check bls (fixed.sourceBinding binding d a) ((fixed.family d a).issuerModel.pk k)
      n (stagedWire base input sha xof) sha xof (run.readTarget DecodedOriginalExport.target)
      checkedInput = some target := by
  intro run emitted read checkedInput
  have registered : run.registered = true := rfl
  have key := (fixed.sourceDeployment _ _ binding).registeredKey d a k
  obtain ⟨tables, success⟩ := (image d a n sha xof input hit provisioned).checked
    (pk := (fixed.family d a).issuerModel.pk k) registered key read
  exact ⟨tables, (Staged.replay_joint run _ registered sha xof).trans (congrArg some finished), success⟩

/-- The selected source record at the completed registered call. -/
theorem registeredEmission_source
    (image : fixed.OrdinaryRepresentation attrs emitFields issuer binding bls portable)
    (d : BindingDigest) (a : Nat) (k : Unit) (n : Nonce) (input : ByteArray)
    (sha : ByteArray → BindingDigest) (xof : ByteArray → Prefix128)
    (hit : sha setup.address = d)
    (provisioned : a = bbsScalarView (toFieldWord (fixedExpand sha
      (bytes (configuredDomainPayload (setup.withDigest d).requestBase)) issuerDomainTag)))
    (out : DecodedOriginalExport)
    (finished : let run := fixed.registeredStagedProgram attrs emitFields d a n input
      run.finish (run.fixedAcquire sha xof) = some out) :
    out.fields = fixed.registeredEmission attrs emitFields d a n input sha xof ∧
    Nonempty (OriginalAcceptedSource (fixed.sourceBinding binding d a)
      ((fixed.family d a).issuerModel.pk k) n (stagedWire base input sha xof) sha xof out.target) := by
  obtain ⟨record, target⟩ := fixed.registeredEmission_finish attrs emitFields d a n input sha xof out finished
  have checked := fixed.registeredEmission_checked attrs emitFields issuer binding
    image d a k n input sha xof hit provisioned out.target target
  exact ⟨record, (check_source checked.2.2).2.2⟩

variable [SampleableType Nonce]

/-- Single-enrollment authentication for the existing registered staged
reader. The ordinary callback and its public game are unchanged. Only the
representation interface connects the ACL2 clauses to their Lean images. -/
theorem provisioned_registered_ordinary_evidence_authentication
    (image : fixed.OrdinaryRepresentation attrs emitFields issuer binding bls portable)
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (pre : ∀ d a, (fixed.family d a).issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client ByteArray) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ d (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet d st n (k.val • p256Generator))
      clientShaCharge qH)
    (shakeBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) :
    schemaPublicRawAuthenticationBound (profile := profile) setup fixed.family pad valid bitsMatch paramsMatch
      [registeredSourceCredentialConfig base]
      (fun d a _ n raw => (fixed.registeredStagedProgram attrs emitFields d a n raw).readTarget DecodedOriginalExport.target)
      pre wallet fallback qH qG s ht hx T U hb V :=
  fixed.provisioned_registered_staged_source_authentication attrs emitFields pad valid bitsMatch paramsMatch
    (primitives base fixed.pairing fixed.bp2 issuer) binding
    (by
      intro d a k n sha xof input out hit provisioned run _ finished
      exact (fixed.registeredEmission_source attrs emitFields issuer binding image
        d a k n input sha xof hit provisioned out finished).2)
    pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V

end FixedSchemaRawSetup
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily
