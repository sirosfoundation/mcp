-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1RegisteredStages
import DeviceBinding.G1PreparationSampler
import DeviceBinding.G1WireProjection

/-! # Joint simulation of a registered BBS, DATE, pseudonym and device presentation -/

namespace DeviceBinding.AcceptedTranscript.G1

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000

variable {L N U k limbs : Nat} {base : BbsEphRequest limbs N L}
variable {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable {ctx : RegisteredFrameContext base date pm} (pub : PublicParameters ctx U)

namespace PublicParameters

/-- All four simulator statements are constructed directly from public data.
The registered device context computes the message from the same envelope
as DATE and the pseudonym, and the simulator generates the nonce point K. -/
def stages (D : Fin N → BlsG1) : RegisteredStagePublic L N U k TomPoint base.transfer :=
  ⟨pub.corePublic D, date, pub.cyclic, pub.datePublic D, pm, pub.pseudonymPublic D,
    registeredDevicePointEncoding, pub.pointContext D⟩

private abbrev position := (atNonce base ctx.request.nonce).bbsPortRequest.indexes

def disclosedMatches (w : PrivateCredential L) : Prop :=
  (fun i => if pub.shown i then some (w.messages i) else none) = publicDisclosed (ctx := ctx)

def nymMatches (w : PrivateCredential L) : Prop :=
  Pseudonym.polynomialValue pm.scopeScalar (fun i => w.messages (position (ctx := ctx) (pm.positions i))) •
    pm.scopePoint = pub.nym

private theorem stages_match (w : PrivateCredential L) (r : Fin N → BLSScalar) (D : Fin N → BlsG1)
    (points : (pub.issued w r).core.points base.pedersen = D) (disclosed : pub.disclosedMatches w)
    (nym : pub.nymMatches w) :
    registeredStagePublic (pub.holder w r D) = pub.stages D := by
  have hb := pub.corePublic_match w r D points disclosed
  have hd := pub.datePublic_match w r D points
  have hp := pub.pseudonymPublic_match w r D points nym
  unfold registeredStagePublic stages
  congr 1

/-- The projectors take the complete response, including the final table on abort.
Count validation only serves to erase the dependent type of the device view. -/
private noncomputable def simBytes (p : RegisteredStagePublic L N U k TomPoint base.transfer)
    (x : BLSScalar) : ProbComp (WireObservation limbs base.transfer) := by
  classical
  exact if count : p.deviceContext.stmt.commitments.length = limbs then
    wireProjection ctx pub.nym count <$> (p.sim p.bbsBase x).run (fun _ => none)
  else pure (none, fun _ => none)

private noncomputable def realNext (w : PrivateCredential L) :
    Option ((Fin N → BlsG1) × (Fin N → BLSScalar)) → ProbComp (WireObservation limbs base.transfer)
  | none => pure (none, fun _ => none)
  | some (D,r) =>
    let h := pub.holder w r D
    wireProjection ctx h.pseudonymStatement.nym (ctx.deviceContext_length D _ _ _) <$>
      (registeredReal h).run (fun _ => none)

private noncomputable def simNext (x : BLSScalar) :
    Option (Fin N → BlsG1) → ProbComp (WireObservation limbs base.transfer)
  | none => pure (none, fun _ => none)
  | some D => pub.simBytes (pub.stages D) x

/-- Sample the real 48-octet core blindings, reject identity commitments, then
run the wide scalar stages and the randomized shared-bit device. -/
noncomputable def wallet (w : PrivateCredential L) : ProbComp (WireObservation limbs base.transfer) :=
  holderPreparationWide base.pedersen w.messages (position (ctx := ctx)) (pub.realNext w)

/-- The simulator consumes public parameters and the honest issuer trapdoor.
It neither receives the device nonce point nor uses the private credential. -/
noncomputable def simulator (x : BLSScalar) : ProbComp (WireObservation limbs base.transfer) :=
  publicPreparation base.pedersen (pub.simNext x)

noncomputable def stageLoss : ℝ≥0∞ :=
  FourEntryHolderConfig.bbsFreshSimulationLoss U N +
    ((dateWideScalarBudget date : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ +
    (((2 * k : Nat) : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ +
      (SharedBitFSPrivacy.candidateCollisionLoss pub.transferSets +
        SharedBitFSPrivacy.localSimulationLoss pub.deviceCap)))

/-- All successful preparations must constitute admitted wallet inputs. The
condition refers to actual witnesses, signed positions and verifier premises. -/
def admitted (w : PrivateCredential L) (x : BLSScalar) : Prop :=
  ∀ r : Fin N → BLSScalar, let D := (pub.issued w r).core.points base.pedersen
    (∀ j, D j ≠ 0) → (pub.holder w r D).Admitted x

/-- Honest-issuer simulation of the complete serialized presentation or abort,
jointly with the complete mixed oracle cache. The sampler uses one core vector.
The disclosed data and pseudonym value are the permitted leakage. -/
theorem registeredFourEntryPrivacy (w : PrivateCredential L) (x : BLSScalar)
    (disclosed : pub.disclosedMatches w) (nym : pub.nymMatches w) (admission : pub.admitted w x)
    (hHT : tomHT ≠ 0) (hEntries : 0 < limbs * base.transfer.reps) :
    viewDistance (pub.wallet w) (pub.simulator x) ≤ preparationSamplerLoss N + pub.stageLoss := by
  apply holderPreparationWide_public_tv base.pedersen pub.cyclic w.messages (position (ctx := ctx))
  · rw [show pub.realNext w none = pub.simNext x none from rfl, viewDistance_same]
    exact bot_le
  · intro D clean
    let r := recoverBlindings base.pedersen pub.cyclic w.messages (position (ctx := ctx)) D
    let h := pub.holder w r D
    have points : (pub.issued w r).core.points base.pedersen = D :=
      points_recover base.pedersen pub.cyclic _ _ _
    have validHolder := admission r
    rw [points] at validHolder
    have count : h.deviceContext.stmt.commitments.length = limbs := ctx.deviceContext_length D _ _ _
    have entries : 0 < h.deviceContext.stmt.commitments.length * base.transfer.reps := count.symm ▸ hEntries
    have compare := registeredReal_sim_tv h (registeredStagePublic h).bbsBase x (validHolder clean) hHT entries
    have project := project_tv (wireProjection ctx pub.nym count)
    have stage := pub.stages_match w r D points disclosed nym
    change viewDistance (wireProjection ctx h.pseudonymStatement.nym count <$> _) (pub.simBytes (pub.stages D) x) ≤ _
    rw [← stage]
    unfold simBytes
    split
    · rw [show h.pseudonymStatement.nym = pub.nym from nym]
      exact (project _ _).trans compare
    · rename_i wrong
      exact (wrong count).elim

end PublicParameters
end DeviceBinding.AcceptedTranscript.G1
