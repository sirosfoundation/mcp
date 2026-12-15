-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CredentialDeviceProjection

/-! # Provenance of the actual commitment randomness before the mixed wallet -/

namespace DeviceBinding.AcceptedTranscript.G1.PreparedSource

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal MeasureTheory
set_option exponentiation.threshold 1024
set_option maxRecDepth 9000

variable {L N U k limbs : Nat} {cfg : TransferConfig}
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
open BbsVectorPrivacy
set_option maxHeartbeats 2600000

variable {base : BbsEphRequest limbs N L} {date : DateRangePortConfig N}
variable {pm : PolynomialPseudonymPortConfig N k} {ctx : RegisteredFrameContext base date pm}
variable (pub : PublicParameters ctx U)

private abbrev coreAt (w : PrivateCredential L) (r : Fin N → BLSScalar) :=
  (pub.issued w r).core.points base.pedersen


def yielded (w : PrivateCredential L) (r : Fin N → BLSScalar)
    (z : WireObservation limbs base.transfer) : Prop :=
  let D := coreAt pub w r
  let h := pub.holder w r D
  r ∈ support (wideBlindings N) ∧ (∀ j, D j ≠ 0) ∧
  z ∈ support (wireProjection ctx h.pseudonymStatement.nym (ctx.deviceContext_length D _ _ _) <$>
    (registeredReal h).run (fun _ => none))

theorem fromWallet (w : PrivateCredential L)
    (z : WireObservation limbs base.transfer) (hz : z ∈ support (pub.wallet w)) (out : z.1 ≠ none) :
    ∃ r, yielded pub w r z := by
  classical
  let next : Option ((Fin N → BlsG1) × (Fin N → BLSScalar)) → ProbComp (WireObservation limbs base.transfer)
    | none => pure (none, fun _ => none)
    | some (D,r) =>
      let h := pub.holder w r D
      wireProjection ctx h.pseudonymStatement.nym (ctx.deviceContext_length D _ _ _) <$>
        (registeredReal h).run (fun _ => none)
  unfold PublicParameters.wallet holderPreparationWide holderPreparationWithBlindings at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨r,hr,hz⟩ := hz
  change z ∈ support (next ((prepareCommitments (coreAt pub w r)).map fun D => (D,r))) at hz
  by_cases ok : ∀ j, coreAt pub w r j ≠ 0
  · have kept : prepareCommitments (coreAt pub w r) = some (coreAt pub w r) := ite_eq_left ok
    erw [kept] at hz
    exact ⟨r,hr,ok,hz⟩
  · have drop : prepareCommitments (coreAt pub w r) = none := ite_eq_right ok
    erw [drop] at hz
    change z ∈ support (pure (none,fun _ => none) : ProbComp _) at hz
    simp only [support_pure,Set.mem_singleton_iff] at hz
    exact (out (congrArg Prod.fst hz)).elim

theorem actual (w : PrivateCredential L) (x : BLSScalar)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (valid : pub.admitted w x)
    (registration : ∀ r, let D := coreAt pub w r
      (∀ j, D j ≠ 0) → registrationAtLimbCount (h := pub.holder w r D) (base := base)
        (ctx.deviceContext_length D _ _ _) ctx pub.bp₂ pub.digest)
    {env : Octets} {input : ByteArray}
    (o : RegisteredWireOutput base date pm pub.digest)
    (parsed : readRegisteredWireOutput base date pm pub.digest ctx.request env input = some o)
    (z : WireObservation limbs base.transfer) (hz : z ∈ support (pub.wallet w))
    (framed : z.1 = some (env,input)) :
    o.request.nonce = ctx.request.nonce ∧ ∃ r, yielded pub w r z ∧
      (BbsPortStatement.ofNative L N o.output.bbs.statement).commitments =
        (pub.issued w r).core.points base.pedersen := by
  obtain ⟨r,hw⟩ := fromWallet pub w z hz (by simp [framed])
  let h := pub.holder w r (coreAt pub w r)
  have link := afterPreparation h (base := base) (ctx.deviceContext_length (coreAt pub w r) _ _ _)
    ctx pub.bp₂ pub.digest pairing (registration r hw.2.1) raw x (valid r hw.2.1)
    env input o parsed z hw.2.2 framed
  exact ⟨link.1,r,hw,link.2⟩

end DeviceBinding.AcceptedTranscript.G1.PreparedSource
