-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1PublicView
import DeviceBinding.G1BbsMixedPrivacy

/-! # Construct all four entries from the same registered request and sampled openings -/

namespace DeviceBinding.AcceptedTranscript.G1

open G9 G2 Socket BbsVectorPrivacy

variable {L N U k limbs : Nat} {base : BbsEphRequest limbs N L}
variable {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable (ctx : RegisteredFrameContext base date pm)

/-- Public statement parameters and the observable scoped pseudonym. The secret
of the honest issuer used by the simulator is supplied separately. -/
structure PublicParameters (ctx : RegisteredFrameContext base date pm) (U : Nat) where
  shown : Fin L → Bool
  plan : IndexPlan (atNonce base ctx.request.nonce).bbsPortRequest shown U
  domain : BLSScalar
  bp₂ : BlsG2
  cyclic : Function.Bijective (fun u : BLSScalar => u • base.pedersen.Y1)
  digest : ByteArray → BindingDigest
  schema : NamesSchema ctx.request base.scope.issuerSchema digest
  deviceCap : Nat
  transferSets : Nat
  bbsRetries : Nat
  nym : BlsG1

/-- The actual credential and device signing secret. All masks and the BBS
commitment blindings are drawn by the experiments. -/
structure PrivateCredential (L : Nat) where
  messages : Fin L → BLSScalar
  signaturePoint : BlsG1
  signatureExponent : BLSScalar
  deviceSecret : P256Scalar

variable {ctx}
variable (pub : PublicParameters ctx U)

def PublicParameters.pointContext (D : Fin N → BlsG1) :=
  ctx.deviceContext D pub.deviceCap pub.transferSets pub.digest

def PublicParameters.issued (w : PrivateCredential L) (r : Fin N → BLSScalar) : HolderInputs L N :=
  ⟨⟨w.messages, (atNonce base ctx.request.nonce).bbsPortRequest.indexes, r⟩,
    pub.shown, pub.domain, pub.bp₂, base.issuer⟩

/-- All device limbs and their BLS blindings are read from the same core vector
as DATE and the pseudonym. The device message uses the registered envelope. -/
noncomputable def PublicParameters.holder (w : PrivateCredential L) (r : Fin N → BLSScalar)
    (D : Fin N → BlsG1) : FourEntryHolderConfig L N U k TomPoint base.transfer :=
  let c := pub.pointContext D
  let limbPos (j : Fin c.stmt.commitments.length) :=
    base.layout.layout.position (Fin.cast (ctx.deviceContext_length D _ _ _) j)
  let h := pub.issued w r
  { request := (atNonce base ctx.request.nonce).bbsPortRequest
    issued := h
    plan := pub.plan
    signaturePoint := w.signaturePoint
    signatureExponent := w.signatureExponent
    bbsRetries := pub.bbsRetries
    dateCfg := date
    dateCyclic := pub.cyclic
    dateTape := (fun _ => 0, fun _ => (0,0,0))
    pseudonymCfg := pm
    digest := pub.digest (bytes (ctx.envelope D))
    nonce := ctx.nonce
    deviceCodec := registeredDevicePointEncoding
    deviceContext := c
    deviceWitness := ⟨fun j => (h.core.opening (limbPos j)).1.val,
      fun j => (h.core.opening (limbPos j)).2, w.deviceSecret⟩ }

def publicDisclosed (i : Fin L) : Option BLSScalar :=
  (ctx.disclosed.find? fun a => a.1 == i).map Prod.snd

/-- Slot zero's public input comes from the disclosed scalars and registered
generators. It has no reference to a credential or to a private opening. -/
def PublicParameters.corePublic (D : Fin N → BlsG1) : BbsPublic L N U :=
  let req := (atNonce base ctx.request.nonce).bbsPortRequest
  let bv := req.generators.P1 + pub.domain • req.generators.Q1 +
    ∑ i, (publicDisclosed (ctx := ctx) i).getD 0 • req.generators.H i
  ⟨req, ⟨bv, req.generators.H ∘ pub.plan.hidden, req.pedersen, D, pub.plan.committedPos,
    pub.bp₂, base.issuer⟩, publicDisclosed (ctx := ctx), pub.domain⟩

def PublicParameters.datePublic (D : Fin N → BlsG1) : DateRangePortStatement :=
  ⟨D date.position, pub.digest (bytes (ctx.envelope D)), ctx.nonce⟩

def PublicParameters.pseudonymPublic (D : Fin N → BlsG1) : PolynomialPseudonymPortStatement k :=
  ⟨D ∘ pm.positions, pub.nym, pub.digest (bytes (ctx.envelope D)), ctx.nonce⟩

theorem points_recover (pg : PedGens BlsG1)
    (cyclic : Function.Bijective (fun u : BLSScalar => u • pg.Y1))
    (messages : Fin L → BLSScalar) (position : Fin N → Fin L) (D : Fin N → BlsG1) :
    (⟨messages,position,recoverBlindings pg cyclic messages position D⟩ : CoreOpenings L N).points pg = D := by
  let g := Equiv.ofBijective _ cyclic
  funext j
  change messages (position j) • pg.Y0 + (g.symm (D j) - g.symm (messages (position j) • pg.Y0)) • pg.Y1 = D j
  rw [sub_smul]
  change _ + (g (g.symm (D j)) - g (g.symm _)) = _
  rw [g.apply_symm_apply, g.apply_symm_apply]
  abel

theorem PublicParameters.corePublic_match (w : PrivateCredential L) (r : Fin N → BLSScalar)
    (D : Fin N → BlsG1) (points : (pub.issued w r).core.points base.pedersen = D)
    (shared : (pub.issued w r).disclosed = publicDisclosed (ctx := ctx)) :
    (pub.holder w r D).bbsPublic = pub.corePublic D := by
  unfold FourEntryHolderConfig.bbsPublic FourEntryHolderConfig.bbsStatement HolderInputs.statement
  simp only [PublicParameters.holder]
  unfold PublicParameters.corePublic
  congr 1
  · congr 1
    · exact congrArg (fun f : Fin L → Option BLSScalar => _ + ∑ i, (f i).getD 0 • base.generators.H i) shared

theorem PublicParameters.datePublic_match (w : PrivateCredential L) (r : Fin N → BLSScalar)
    (D : Fin N → BlsG1) (points : (pub.issued w r).core.points base.pedersen = D) :
    (pub.holder w r D).dateStatement = pub.datePublic D := by
  exact congrArg (fun v : Fin N → BlsG1 => (⟨v date.position, pub.digest (bytes (ctx.envelope D)), ctx.nonce⟩ :
    DateRangePortStatement)) points

theorem PublicParameters.pseudonymPublic_match (w : PrivateCredential L) (r : Fin N → BLSScalar)
    (D : Fin N → BlsG1) (points : (pub.issued w r).core.points base.pedersen = D)
    (nym : (pub.holder w r D).pseudonymStatement.nym = pub.nym) :
    (pub.holder w r D).pseudonymStatement = pub.pseudonymPublic D := by
  unfold FourEntryHolderConfig.pseudonymStatement CoreOpenings.pseudonymStatement PublicParameters.pseudonymPublic
  congr 1
  · exact congrArg (fun v : Fin N → BlsG1 => v ∘ pm.positions) points

end DeviceBinding.AcceptedTranscript.G1
