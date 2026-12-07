-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2RegisteredCompleteness
import DeviceBinding.SharedCorePresentationPrivacy

/-! # Public view of one registered four-entry presentation

The request fixes the verifier, nonce, disclosures, predicate parameters, positions,
scope and exposed pseudonym. The public sampler generates one commitment vector,
including the real identity rejection. It does not need the committed messages.
The serializer receives the resulting public BBS, DATE, pseudonym and device data.
-/

namespace DeviceBinding.AcceptedTranscript.G1

open OracleComp OracleSpec Socket G2

variable {N k limbs L : Nat} {base : BbsEphRequest limbs N L}
variable {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable (ctx : RegisteredFrameContext base date pm)

/-- Everything fixed by preparing the commitment vector before the entry proofs.
The public nonce point K is generated later by the device stage. -/
structure PublicView (N k limbs : Nat) where
  core : Fin N → BlsG1
  envelope : Octets
  dateCommitment : BlsG1
  seedCommitments : Fin k → BlsG1
  deviceCommitments : Fin limbs → BlsG1
  disclosedWords : List Octets
  nonce : PluginNonce
  nym : BlsG1

def publicView (nym : BlsG1) (D : Fin N → BlsG1) : PublicView N k limbs :=
  ⟨D, ctx.envelope D, D date.position, D ∘ pm.positions, D ∘ base.layout.layout.position,
    ctx.disclosedBytes, ctx.nonce, nym⟩

/-- Keep the common commitments only if every point passes the wallet identity check. -/
noncomputable def prepareCommitments (D : Fin N → BlsG1) : Option (Fin N → BlsG1) := by
  classical
  exact if ∀ j, D j ≠ 0 then some D else none

/-- Use the supplied blindings at the actual raw-message and registered signed-index reads. -/
noncomputable def holderPreparationWithBlindings (pg : PedGens BlsG1) (messages : Fin L → BLSScalar)
    (position : Fin N → Fin L) (blindings : ProbComp (Fin N → BLSScalar)) {A : Type}
    (next : Option ((Fin N → BlsG1) × (Fin N → BLSScalar)) → ProbComp A) : ProbComp A := do
  let r ← blindings
  let core : CoreOpenings L N := ⟨messages,position,r⟩
  next ((prepareCommitments (core.points pg)).map (fun D => (D,r)))

/-- Uniform opening generation with the actual raw-message and registered signed-index reads. -/
noncomputable def holderPreparation (pg : PedGens BlsG1) (messages : Fin L → BLSScalar)
    (position : Fin N → Fin L) {A : Type}
    (next : Option ((Fin N → BlsG1) × (Fin N → BLSScalar)) → ProbComp A) : ProbComp A :=
  holderPreparationWithBlindings pg messages position ($ᵗ (Fin N → BLSScalar)) next

/-- Sample the entire public vector by multiplying independent scalars by Y₁.
No issuer, device or wallet secret is an argument. -/
noncomputable def publicPreparation (pg : PedGens BlsG1) {A : Type}
    (next : Option (Fin N → BlsG1) → ProbComp A) : ProbComp A := do
  let u ← $ᵗ (Fin N → BLSScalar)
  next (prepareCommitments (fun j => u j • pg.Y1))

private noncomputable def openingShift (s : Fin N → BLSScalar) :
    (Fin N → BLSScalar) ≃ (Fin N → BLSScalar) :=
  Equiv.piCongrRight fun j => Equiv.addLeft (s j)

/-- In an honest continuation, retain the exact openings of the sampled points.
The inverse serves only to express this change of variables in the proof. -/
noncomputable def recoverBlindings (pg : PedGens BlsG1)
    (cyclic : Function.Bijective (fun u : BLSScalar => u • pg.Y1))
    (messages : Fin L → BLSScalar) (position : Fin N → Fin L) (D : Fin N → BlsG1) : Fin N → BLSScalar :=
  fun j => (Equiv.ofBijective _ cyclic).symm (D j) -
    (Equiv.ofBijective _ cyclic).symm (messages (position j) • pg.Y0)

/-- Coupling for the entire accepted vector and the original private blindings: all
four entries can read the same positions, even when two plugins share one index. -/
theorem holderPreparation_public (pg : PedGens BlsG1)
    (cyclic : Function.Bijective (fun u : BLSScalar => u • pg.Y1))
    (messages : Fin L → BLSScalar) (position : Fin N → Fin L) {A : Type}
    (next : Option ((Fin N → BlsG1) × (Fin N → BLSScalar)) → ProbComp A) :
    holderPreparation pg messages position next =ᵈ publicPreparation pg (fun q =>
      next (q.map fun D => (D,recoverBlindings pg cyclic messages position D))) := by
  classical
  let g := Equiv.ofBijective _ cyclic
  let s : Fin N → BLSScalar := fun j => g.symm (messages (position j) • pg.Y0)
  let e := openingShift s
  let view (u : Fin N → BLSScalar) := fun j => u j • pg.Y1
  let step (u : Fin N → BLSScalar) := next ((prepareCommitments (view u)).map
    fun D => (D,recoverBlindings pg cyclic messages position D))
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).bind_left step
  rw [bind_map_left] at law
  refine (EvalDistEq.rfl.bind (mx := ($ᵗ (Fin N → BLSScalar))) (fun r => ?_)).trans law
  let core : CoreOpenings L N := ⟨messages,position,r⟩
  have pts : core.points pg = view (e r) := by
    funext j
    change messages (position j) • pg.Y0 + r j • pg.Y1 = (s j + r j) • pg.Y1
    rw [add_smul]
    exact congrArg (· + r j • pg.Y1) (g.apply_symm_apply _).symm
  have blind : recoverBlindings pg cyclic messages position (view (e r)) = r := by
    funext j
    change g.symm (g (s j + r j)) - s j = r j
    rw [g.symm_apply_apply, add_sub_cancel_left]
  change next ((prepareCommitments (core.points pg)).map (fun D => (D,r))) =ᵈ step (e r)
  rw [pts]
  unfold step prepareCommitments
  split
  · simp only [Option.map_some, blind]
    rfl
  · rfl

/-- Joint public-data distribution conditional on the disclosed pseudonym value.
All plugin projections and the envelope come from one generated vector. -/
theorem publicView_law (nym : BlsG1) (pg : PedGens BlsG1)
    (cyclic : Function.Bijective (fun u : BLSScalar => u • pg.Y1))
    (messages : Fin L → BLSScalar) (position : Fin N → Fin L) :
    holderPreparation pg messages position (fun q => pure (q.map fun p => publicView ctx nym p.1)) =ᵈ
      publicPreparation pg (fun q => pure (q.map (publicView ctx nym))) := by
  simpa only [Option.map_map, Function.comp_def] using
    (holderPreparation_public pg cyclic messages position (fun q => pure (q.map fun p => publicView ctx nym p.1)))

/-- Registered serializer with only public inputs: the holder and simulator use this same
function on completed transcripts, and expose none on abort. -/
def framePublic (nym : BlsG1) (out : BbsStageOutput L N × Agm.Range.Proof BLSScalar BlsG1 ×
    Pseudonym.Proof BLSScalar k × SharedBitLocalPrivacy.View BlsG1 TomPoint limbs) : Option (Octets × ByteArray) := do
  let (bbs, range, pseudonym, device) := out
  let eph ← frameDeviceView base.transfer device
  if width : range.digits.length = date.digitCount then
    let words : BbsProofWords (L - ctx.disclosedBytes.length) N := packBbs _ bbs.1 bbs.2
    return (ctx.envelope words.commitments, ctx.presentation words
      (frameDateRangeProof range.c (dateDigitsOf range width)) (framePolynomialPseudonymProof nym pseudonym)
      (octets (eph.encode base.transfer)))
  else none

theorem framePublic_g2 {U : Nat} {cfg : TransferConfig}
    (h : FourEntryHolderConfig L N U k TomPoint cfg) {base' : BbsEphRequest h.deviceContext.stmt.commitments.length N L}
    (registered : RegisteredFrameContext (holderVerifierBase cfg base') h.dateCfg h.pseudonymCfg) (out : h.Output) :
    framePublic registered h.pseudonymStatement.nym out = frameHolderOutput h registered out := rfl

end DeviceBinding.AcceptedTranscript.G1
