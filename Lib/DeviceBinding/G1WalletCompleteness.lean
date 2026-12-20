-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1RegisteredPrivacy
import DeviceBinding.G1RegisteredDateTape

/-! # Honest completeness before the G1 wallet samples its common commitments -/

namespace DeviceBinding.AcceptedTranscript.G1

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal MeasureTheory
set_option exponentiation.threshold 1024
set_option maxRecDepth 9000

variable {L N U k limbs : Nat} {cfg : TransferConfig}
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
private abbrev Pairing (GT : Type) [AddCommGroup GT] [Module BLSScalar GT] :=
  BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT

/-- Transport the existing G2 registration along the device commitment list length. -/
def registrationAtLimbCount {h : FourEntryHolderConfig L N U k TomPoint cfg}
    {base : BbsEphRequest limbs N L} (e : h.deviceContext.stmt.commitments.length = limbs)
    (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
    (bp : BlsG2) (digest : ByteArray → BindingDigest) : Prop := by
  subst limbs
  exact HolderRegistration h ctx bp digest

abbrev signerTailBound (h : FourEntryHolderConfig L N U k TomPoint cfg) (tail : ℝ≥0∞) :=
  ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
    let T := SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho
    let α := zeroRepresentativeMass (h.deviceContext.message T) h.deviceContext.digest
    (α + SignatureRetry.chordBudget * (1 - α)) ^ h.deviceContext.cap ≤ tail

/-- Count a missing presentation as failure and re-run the registered byte verifier
on a returned presentation and its actual final mixed table. -/
noncomputable def verifyWalletObservation {base : BbsEphRequest limbs N L} {date : DateRangePortConfig N}
    {pm : PolynomialPseudonymPortConfig N k} (ctx : RegisteredFrameContext base date pm)
    (bp : BlsG2) (digest : ByteArray → BindingDigest) (pairing : Pairing GT)
    (z : WireObservation limbs base.transfer) : ProbComp Bool :=
  match z with
  | (none,_) => pure false
  | (some (env,input),cache) => Prod.fst <$> (verifyHonestWire (profile := .sharedBit) (base := base)
      (date := date) (pm := pm) digest pairing bp (deviceSignatureRepresentative ∘ digest)
      ctx.request env input).run cache

private theorem afterPreparation (h : FourEntryHolderConfig L N U k TomPoint cfg)
    {base : BbsEphRequest limbs N L} (count : h.deviceContext.stmt.commitments.length = limbs)
    (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
    (bp : BlsG2) (digest : ByteArray → BindingDigest) (pairing : Pairing GT)
    (hd : h.deviceContext.digest = digest) (reg : registrationAtLimbCount (h := h) count ctx bp digest)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (x : BLSScalar)
    (valid : h.Admitted x) (tail ε : ℝ≥0∞) (ht : signerTailBound h tail)
    (budget : h.abortLoss tail + bbsAttemptSamplerLoss U N ≤ ε) :
    Pr{let b ← ((wireProjection ctx h.pseudonymStatement.nym count <$>
      (registeredReal h).run (fun _ => none)) >>= verifyWalletObservation ctx bp digest pairing)}[b = false] ≤ ε := by
  subst limbs
  let project : Option h.Output × h.Cache → WireObservation h.deviceContext.stmt.commitments.length cfg :=
    wireProjection ctx h.pseudonymStatement.nym rfl
  let check : WireObservation h.deviceContext.stmt.commitments.length cfg → ProbComp Bool := verifyWalletObservation ctx bp digest pairing
  let K := fun z : Option h.Output × h.Cache => check (project z)
  change Pr{let b ← ((project <$> (registeredReal h).run (fun _ => none)) >>= check)}[b = false] ≤ ε
  erw [bind_map_left]
  change Pr{let b ← ((registeredReal h).run (fun _ => none) >>= K)}[b = false] ≤ ε
  rw [((registeredReal_eq_fixedDateMixture h _).bind_left K).prEvent_eq, bind_assoc]
  apply Socket.prEvent_bind_le_of_support
  intro t _
  let htape := { h with dateTape := t }
  change HolderRegistration h ctx bp digest at reg
  have regT : HolderRegistration htape ctx bp digest := by cases reg; constructor <;> assumption
  have validT : htape.Admitted x := by
    rcases valid with ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, hm⟩, he⟩
    exact ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, ⟨hm.generators, hm.commitments, hm.messages, hm.openings⟩⟩, he⟩
  have g2 := (registeredFourEntryCompleteness htape ctx bp digest pairing regT raw x validT tail ht).2
  have law : ((fourEntryHolderWideBbs htape).run (fun _ => none) >>= fun z =>
      verifyWalletObservation ctx bp digest pairing (wireProjection ctx h.pseudonymStatement.nym rfl z)) =ᵈ
      Prod.fst <$> checkReturned ((fourEntryHolderWideBbs htape).run (fun _ => none))
        (verifyFramedOutput htape ctx bp digest pairing) := by
    unfold checkReturned
    rw [map_bind]
    apply EvalDistEq.bind_right
    rintro ⟨_ | a,cache⟩
    · simp [wireProjection, verifyWalletObservation]
    · change _ =ᵈ Prod.fst <$> verifyFramedOutput htape ctx bp digest pairing a cache
      unfold verifyFramedOutput
      change verifyWalletObservation ctx bp digest pairing (frameHolderOutput htape ctx a, cache) =ᵈ _
      cases emitted : frameHolderOutput htape ctx a with
      | none => simp [verifyWalletObservation]
      | some words => cases words; simp only [verifyWalletObservation, hd, htape]; rfl
  rw [law.prEvent_eq, prEvent_map]
  exact g2.trans budget

namespace PublicParameters

variable {base : BbsEphRequest limbs N L} {date : DateRangePortConfig N}
variable {pm : PolynomialPseudonymPortConfig N k} {ctx : RegisteredFrameContext base date pm}
variable (pub : PublicParameters ctx U)

private abbrev coreAt (w : PrivateCredential L) (r : Fin N → BLSScalar) :=
  (pub.issued w r).core.points base.pedersen

/-- An empty-cache run of the G1 wallet, including its initial common commitment
preparation. Count both a missing frame and rejection of the returned bytes. -/
theorem walletCompleteness (w : PrivateCredential L) (x : BLSScalar) (pairing : Pairing GT)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (valid : pub.admitted w x)
    (ε_G2 : ℝ≥0∞) (signerTail : (Fin N → BLSScalar) → ℝ≥0∞)
    (registration : ∀ r, let D := pub.coreAt w r
      (∀ j, D j ≠ 0) → registrationAtLimbCount (h := pub.holder w r D) (base := base)
        (ctx.deviceContext_length D _ _ _) ctx pub.bp₂ pub.digest)
    (retry : ∀ r, let D := pub.coreAt w r
      (∀ j, D j ≠ 0) → signerTailBound (pub.holder w r D) (signerTail r))
    (budget : ∀ r, let D := pub.coreAt w r
      (∀ j, D j ≠ 0) → (pub.holder w r D).abortLoss (signerTail r) + bbsAttemptSamplerLoss U N ≤ ε_G2) :
    Pr{let b ← (pub.wallet w >>= verifyWalletObservation ctx pub.bp₂ pub.digest pairing)}[b = false] ≤
      (N : ℝ≥0∞) / blsOrder + (N : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ + ε_G2 := by
  classical
  let check := verifyWalletObservation ctx pub.bp₂ pub.digest pairing
  let next : Option ((Fin N → BlsG1) × (Fin N → BLSScalar)) → ProbComp (WireObservation limbs base.transfer)
    | none => pure (none, fun _ => none)
    | some (D,r) =>
      let h := pub.holder w r D
      wireProjection ctx h.pseudonymStatement.nym (ctx.deviceContext_length D _ _ _) <$>
        (registeredReal h).run (fun _ => none)
  let run (r : Fin N → BLSScalar) : ProbComp Bool := do
    let D := pub.coreAt w r
    if ∀ j, D j ≠ 0 then
      let h := pub.holder w r D
      (wireProjection ctx h.pseudonymStatement.nym (ctx.deviceContext_length D _ _ _) <$>
        (registeredReal h).run (fun _ => none)) >>= check
    else pure false
  have walletLaw : (pub.wallet w >>= check) =ᵈ (wideBlindings N >>= run) := by
    unfold wallet holderPreparationWide holderPreparationWithBlindings
    rw [bind_assoc]
    apply EvalDistEq.bind_right
    intro r
    change (next ((prepareCommitments (pub.coreAt w r)).map fun D => (D,r)) >>= check) =ᵈ run r
    by_cases ok : ∀ j, pub.coreAt w r j ≠ 0
    · have kept : prepareCommitments (pub.coreAt w r) = some (pub.coreAt w r) := ite_eq_left ok
      erw [kept]
      simp only [run, ite_eq_left ok]
      rfl
    · have rejected : prepareCommitments (pub.coreAt w r) = none := ite_eq_right ok
      erw [rejected]
      simp only [run, ite_eq_right ok]
      rfl
  have nonzero : base.pedersen.Y1 ≠ 0 := by
    intro hz
    exact zero_ne_one (pub.cyclic.injective (a₁ := 0) (a₂ := 1) (by simp [hz]))
  let sample := ($ᵗ (Fin N → BLSScalar))
  have idBound := uniformOpening_commitment_abort_le (pub.issued w (fun _ => 0)).core base.pedersen nonzero
  have uniform : Pr{let b ← sample >>= run}[b = false] ≤ (N : ℝ≥0∞) / blsOrder + ε_G2 := by
    refine (prEvent_bind_le_prEvent_add_of_support sample run (fun r => ∃ j, pub.coreAt w r j = 0)
      (fun b => b = false) (ε := ε_G2) ?_).trans (add_le_add idBound le_rfl)
    intro r _ good
    have clean : ∀ j, pub.coreAt w r j ≠ 0 := fun j eq => good ⟨j,eq⟩
    simp only [run, ite_eq_left clean]
    exact afterPreparation (pub.holder w r (pub.coreAt w r)) (base := base) (ctx.deviceContext_length _ _ _ _)
      ctx pub.bp₂ pub.digest pairing rfl (registration r clean) raw x (valid r clean)
      (signerTail r) ε_G2 (retry r clean) (budget r clean)
  let : MeasurableSpace (Fin N → BLSScalar) := ⊤
  let : MeasurableSpace Bool := ⊤
  rw [walletLaw.prEvent_eq]
  have tv := (measureETVDist_bind_le (wideBlindings N) sample run Measurable.of_discrete).trans (wideBlindings_tv N)
  exact (prEvent_le_prEvent_add_measureETVDist _ _ (fun b => b = false) Measurable.of_discrete).trans
    ((add_le_add uniform tv).trans_eq (by unfold preparationSamplerLoss; ac_rfl))

end PublicParameters
end DeviceBinding.AcceptedTranscript.G1
