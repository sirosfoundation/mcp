-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchDisclosureRows
import DeviceBinding.AnonymousSearchPickedIssuance

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {L limbs N honest controlled : Nat} (base : BbsEphRequest limbs N L)
local notation "Out" => SelectedOutput base
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ a : BlsG1, pairing a bp2 = 0 → a = 0)
variable (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
variable (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
variable (ok : SelectedOutput base → Bool)
local notation "I" => (base.issuerSetup bp2).issuerModel keyGen key sign
local notation "V" => verifier base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "tail" => parsedTail base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "Obs" => InnerDigestNative.Observation Out limbs base.transfer.reps
open SharedShaReplay.AuxiliaryTrials Rewinding
local notation "R" => G9.runtimeBbsVerifierPort base pairing bp2
  (fun o : WidthChecked base => o.val) (fun o => o.property)

theorem scalarAddress (o : WidthChecked base) : registeredScalarAddress base.pedersen V 0 o.val =
    (bytes bbsChallengeDst,bytes o.val.2.bbs.challengePayload) := by
  have observed := bbsPort_checked base pairing bp2 o
  change (bytes bbsChallengeDst, (R).payload ((bbsPort base pairing bp2).statement o.val)
    ((R).fs.firstMsg ((bbsPort base pairing bp2).statement o.val) ((bbsPort base pairing bp2).proof o.val))) = _
  rw [observed.1,observed.2]
  exact congrArg (Prod.mk (bytes bbsChallengeDst)) (G9.runtimeBbsPayload_original base pairing bp2
    (fun u : WidthChecked base => u.val) (fun u => u.property) o)

theorem scalarCheck (o : WidthChecked base) (c : Nat) :
    let slot := (V).scalar 0
    slot.fs.accepts (slot.statement o.val) (slot.proof o.val) c =
      (bbsPortFs (G9.atNonce base o.val.1).bbsPortRequest (base.pairingData pairing bp2)).accepts
        (BbsPortStatement.ofNative L N o.val.2.bbs.statement) o.val.2.bbs.proof c := by
  have observed := bbsPort_checked base pairing bp2 o
  change (R).fs.accepts ((bbsPort base pairing bp2).statement o.val) ((bbsPort base pairing bp2).proof o.val) c = _
  rw [observed.1,observed.2]
  rfl

theorem deviceCheck (p : Profile) (valid : base.transfer.Valid) (a : Obs) :
    localDeviceOK base I V p tomGT tomHT valid a = true ↔
      checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative a.inner) base.pedersen
        (a.binding,observationWords p (valid.challengeMax.trans (by decide)) a)
        a.output.2.retained.retained.2.statement a.output.2.retained.retained.2.wire = true := by
  classical
  rw [checkConcreteEPH_iff]
  unfold localDeviceOK
  rw [decide_eq_true_eq]
  let r := G9.atNonce base a.output.1
  let st := a.output.2.retained.retained.2.statement
  let first := a.output.2.retained.retained.2.wire.first
  let response := a.output.2.retained.retained.2.wire.responses
  change nativeDeviceChecks _ _ _ _ _ ((G9.deviceCodec base).nativeStatement (G9.toDeviceStmt base st) base.transfer.bx)
    (⟨(G9.deviceCodec base).nativeFirst (G9.toDeviceStmt base st) first,response⟩,_) ↔ _
  rw [G9.nativeStatement_original base (n := a.output.1) st base.transfer.bx,
    G9.nativeFirst_original base (n := a.output.1) st first]
  rfl

end DeviceBinding.AnonymousEnrollment.Search.Runtime
