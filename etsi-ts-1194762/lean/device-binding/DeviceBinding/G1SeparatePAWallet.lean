-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2SeparatePARelease
import DeviceBinding.G1WalletCompleteness

/-! # Separate-PA wallet completeness from common commitment sampling to bytes -/

namespace DeviceBinding.AcceptedTranscript.G1

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal MeasureTheory
set_option exponentiation.threshold 1024
set_option maxRecDepth 9000

variable {L N U k limbs : Nat} {cfg : TransferConfig}
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
private abbrev Pairing (GT : Type) [AddCommGroup GT] [Module BLSScalar GT] :=
  BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT

abbrev SeparateTable (n : Nat) (c : TransferConfig) :=
  Cache Key (MixedChallenge .separatePA n c.reps c.bc)

abbrev SeparateObservation (n : Nat) (c : TransferConfig) :=
  Option (Octets × ByteArray) × SeparateTable n c

/-- Sample the registered DATE tape before the four stages. Each execution
uses one fixed independent tape and the entire current separate-PA table. -/
noncomputable def runSeparateStages (h : FourEntryHolderConfig L N U k TomPoint cfg)
    {base : BbsEphRequest limbs N L} (count : h.deviceContext.stmt.commitments.length = limbs)
    (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
    (start : SeparateTable limbs cfg) : ProbComp (SeparateObservation limbs cfg) := by
  subst limbs
  exact registeredDateWideTape h.dateCfg >>= fun t =>
    (SeparatePA.wallet {h with dateTape := t} ctx).run start

/-- Count a missing presentation as failure and re-run the registered byte verifier
on a returned presentation and its actual final mixed table. -/
noncomputable def verifySeparateObservation {base : BbsEphRequest limbs N L} {date : DateRangePortConfig N}
    {pm : PolynomialPseudonymPortConfig N k} (ctx : RegisteredFrameContext base date pm)
    (bp : BlsG2) (digest : ByteArray → BindingDigest) (pairing : Pairing GT)
    (z : SeparateObservation limbs base.transfer) : ProbComp Bool :=
  match z with
  | (none,_) => pure false
  | (some (env,input),cache) => Prod.fst <$> (verifyHonestWire (profile := .separatePA) (base := base)
      (date := date) (pm := pm) digest pairing bp (deviceSignatureRepresentative ∘ digest)
      ctx.request env input).run cache

private theorem separateAfterPreparation (h : FourEntryHolderConfig L N U k TomPoint cfg)
    {base : BbsEphRequest limbs N L} (count : h.deviceContext.stmt.commitments.length = limbs)
    (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
    (bp : BlsG2) (digest : ByteArray → BindingDigest) (pairing : Pairing GT)
    (hd : h.deviceContext.digest = digest) (reg : registrationAtLimbCount (h := h) count ctx bp digest)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (x : BLSScalar)
    (valid : h.Admitted x) (tail ε : ℝ≥0∞) (ht : signerTailBound h tail)
    (budget : h.abortLoss tail + bbsAttemptSamplerLoss U N ≤ ε) :
    Pr{let b ← (runSeparateStages h count ctx (fun _ => none) >>= verifySeparateObservation ctx bp digest pairing)}[b = false] ≤ ε := by
  subst limbs
  let check : SeparateObservation h.deviceContext.stmt.commitments.length cfg → ProbComp Bool :=
    verifySeparateObservation ctx bp digest pairing
  change Pr{let b ← ((registeredDateWideTape h.dateCfg >>= fun t =>
    (SeparatePA.wallet {h with dateTape := t} ctx).run (fun _ => none)) >>= check)}[b = false] ≤ ε
  rw [bind_assoc]
  apply Socket.prEvent_bind_le_of_support
  intro t _
  let htape := { h with dateTape := t }
  change HolderRegistration h ctx bp digest at reg
  have regT : HolderRegistration htape ctx bp digest := by cases reg; constructor <;> assumption
  have validT : htape.Admitted x := by
    rcases valid with ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, hm⟩, he⟩
    exact ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, ⟨hm.generators, hm.commitments, hm.messages, hm.openings⟩⟩, he⟩
  have g2 := SeparatePA.wallet_failure_le htape ctx bp digest pairing regT raw x validT tail ht
  have law : ((SeparatePA.wallet htape ctx).run (fun _ => none) >>= verifySeparateObservation ctx bp digest pairing) =ᵈ
      Prod.fst <$> checkReturned ((SeparatePA.wallet htape ctx).run (fun _ => none))
        (SeparatePA.checkBytes htape ctx bp digest pairing) := by
    unfold checkReturned
    rw [map_bind]
    apply EvalDistEq.bind_right
    rintro ⟨_ | ⟨env,input⟩,cache⟩
    · simp [verifySeparateObservation]
    · change _ =ᵈ Prod.fst <$> SeparatePA.checkBytes htape ctx bp digest pairing (env,input) cache
      simp only [SeparatePA.checkBytes, verifySeparateObservation, htape, hd]
      exact EvalDistEq.rfl
  erw [law.prEvent_eq, prEvent_map]
  exact g2.trans budget

private theorem separateStages_success (h : FourEntryHolderConfig L N U k TomPoint cfg)
    {base : BbsEphRequest limbs N L} (count : h.deviceContext.stmt.commitments.length = limbs)
    (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
    (bp : BlsG2) (digest : ByteArray → BindingDigest) (pairing : Pairing GT)
    (hd : h.deviceContext.digest = digest) (reg : registrationAtLimbCount (h := h) count ctx bp digest)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (x : BLSScalar)
    (valid : h.Admitted x) (start finish : SeparateTable limbs cfg)
    (env : Octets) (input : ByteArray)
    (ho : (some (env,input),finish) ∈ support (runSeparateStages h count ctx start)) :
    (verifyHonestWire (base := holderVerifierBase cfg base) (date := h.dateCfg) (pm := h.pseudonymCfg)
      digest pairing bp (deviceSignatureRepresentative ∘ digest)
      ctx.request env input).run finish = pure (true,finish) := by
  subst limbs
  unfold runSeparateStages at ho
  rw [mem_support_bind_iff] at ho
  obtain ⟨t,_,hs⟩ := ho
  let htape := { h with dateTape := t }
  change HolderRegistration h ctx bp digest at reg
  have regT : HolderRegistration htape ctx bp digest := by cases reg; constructor <;> assumption
  have validT : htape.Admitted x := by
    rcases valid with ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, hm⟩, he⟩
    exact ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, ⟨hm.generators, hm.commitments, hm.messages, hm.openings⟩⟩, he⟩
  have ok := SeparatePA.wallet_success htape ctx bp digest pairing regT raw x validT start finish env input hs
  simpa only [htape, hd] using ok

namespace PublicParameters

variable {base : BbsEphRequest limbs N L} {date : DateRangePortConfig N}
variable {pm : PolynomialPseudonymPortConfig N k} {ctx : RegisteredFrameContext base date pm}
variable (pub : PublicParameters ctx U)

private abbrev separateCore (w : PrivateCredential L) (r : Fin N → BLSScalar) :=
  (pub.issued w r).core.points base.pedersen

private noncomputable def separateNext (start : SeparateTable limbs base.transfer) (w : PrivateCredential L) :
    Option ((Fin N → BlsG1) × (Fin N → BLSScalar)) → ProbComp (SeparateObservation limbs base.transfer)
  | none => pure (none,start)
  | some (D,r) =>
    runSeparateStages (pub.holder w r D) (ctx.deviceContext_length D _ _ _) ctx start

/-- The caller sees only an abort or the encoded presentation and the final full
cache. The identity check precedes all four stages, including DATE sampling. -/
noncomputable def separateWalletAfter (start : SeparateTable limbs base.transfer) (w : PrivateCredential L) :
    ProbComp (SeparateObservation limbs base.transfer) :=
  holderPreparationWide base.pedersen w.messages (atNonce base ctx.request.nonce).bbsPortRequest.indexes
    (pub.separateNext start w)

noncomputable def separateWallet (w : PrivateCredential L) : ProbComp (SeparateObservation limbs base.transfer) :=
  pub.separateWalletAfter (fun _ => none) w

/-- Every returned presentation verifies on its exact final table, even when
the wallet started with pre-existing answers. No freshness budget is used. -/
theorem separateWallet_success (w : PrivateCredential L) (x : BLSScalar) (pairing : Pairing GT)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (valid : pub.admitted w x)
    (registration : ∀ r, let D := pub.separateCore w r
      (∀ j, D j ≠ 0) → registrationAtLimbCount (h := pub.holder w r D) (base := base)
        (ctx.deviceContext_length D _ _ _) ctx pub.bp₂ pub.digest)
    (start finish : SeparateTable limbs base.transfer) (env : Octets) (input : ByteArray)
    (ho : (some (env,input),finish) ∈ support (pub.separateWalletAfter start w)) :
    (verifyHonestWire (base := base) (date := date) (pm := pm) pub.digest pairing pub.bp₂
      (deviceSignatureRepresentative ∘ pub.digest) ctx.request env input).run finish =
      pure (true,finish) := by
  classical
  unfold separateWalletAfter holderPreparationWide holderPreparationWithBlindings at ho
  rw [mem_support_bind_iff] at ho
  obtain ⟨r,_,hs⟩ := ho
  change _ ∈ support (pub.separateNext start w
    ((prepareCommitments (pub.separateCore w r)).map fun D => (D,r))) at hs
  by_cases ok : ∀ j, pub.separateCore w r j ≠ 0
  · have kept : prepareCommitments (pub.separateCore w r) = some (pub.separateCore w r) := ite_eq_left ok
    rw [kept] at hs
    exact separateStages_success (pub.holder w r (pub.separateCore w r)) (base := base)
      (ctx.deviceContext_length _ _ _ _) ctx pub.bp₂ pub.digest pairing rfl (registration r ok) raw x
      (valid r ok) start finish env input hs
  · have rejected : prepareCommitments (pub.separateCore w r) = none := ite_eq_right ok
    rw [rejected] at hs
    simp [separateNext] at hs

/-- An empty-cache run of the G1 wallet, including its initial common commitment
preparation. Count both a missing frame and rejection of the returned bytes. -/
theorem separateWalletCompleteness (w : PrivateCredential L) (x : BLSScalar) (pairing : Pairing GT)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (valid : pub.admitted w x)
    (ε_G2 : ℝ≥0∞) (signerTail : (Fin N → BLSScalar) → ℝ≥0∞)
    (registration : ∀ r, let D := pub.separateCore w r
      (∀ j, D j ≠ 0) → registrationAtLimbCount (h := pub.holder w r D) (base := base)
        (ctx.deviceContext_length D _ _ _) ctx pub.bp₂ pub.digest)
    (retry : ∀ r, let D := pub.separateCore w r
      (∀ j, D j ≠ 0) → signerTailBound (pub.holder w r D) (signerTail r))
    (budget : ∀ r, let D := pub.separateCore w r
      (∀ j, D j ≠ 0) → (pub.holder w r D).abortLoss (signerTail r) + bbsAttemptSamplerLoss U N ≤ ε_G2) :
    Pr{let b ← (pub.separateWallet w >>= verifySeparateObservation ctx pub.bp₂ pub.digest pairing)}[b = false] ≤
      (N : ℝ≥0∞) / blsOrder + (N : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ + ε_G2 := by
  classical
  let check := verifySeparateObservation ctx pub.bp₂ pub.digest pairing
  let next : Option ((Fin N → BlsG1) × (Fin N → BLSScalar)) → ProbComp (SeparateObservation limbs base.transfer)
    | none => pure (none, fun _ => none)
    | some (D,r) =>
      let h := pub.holder w r D
      runSeparateStages h (ctx.deviceContext_length D _ _ _) ctx (fun _ => none)
  let run (r : Fin N → BLSScalar) : ProbComp Bool := do
    let D := pub.separateCore w r
    if ∀ j, D j ≠ 0 then
      let h := pub.holder w r D
      (runSeparateStages h (ctx.deviceContext_length D _ _ _) ctx (fun _ => none)) >>= check
    else pure false
  have walletLaw : (pub.separateWallet w >>= check) =ᵈ (wideBlindings N >>= run) := by
    unfold separateWallet separateWalletAfter holderPreparationWide holderPreparationWithBlindings
    rw [bind_assoc]
    apply EvalDistEq.bind_right
    intro r
    change (next ((prepareCommitments (pub.separateCore w r)).map fun D => (D,r)) >>= check) =ᵈ run r
    by_cases ok : ∀ j, pub.separateCore w r j ≠ 0
    · have kept : prepareCommitments (pub.separateCore w r) = some (pub.separateCore w r) := ite_eq_left ok
      erw [kept]
      simp only [run, ite_eq_left ok]
      rfl
    · have rejected : prepareCommitments (pub.separateCore w r) = none := ite_eq_right ok
      erw [rejected]
      simp only [run, ite_eq_right ok]
      rfl
  have nonzero : base.pedersen.Y1 ≠ 0 := by
    intro hz
    exact zero_ne_one (pub.cyclic.injective (a₁ := 0) (a₂ := 1) (by simp [hz]))
  let sample := ($ᵗ (Fin N → BLSScalar))
  have idBound := uniformOpening_commitment_abort_le (pub.issued w (fun _ => 0)).core base.pedersen nonzero
  have uniform : Pr{let b ← sample >>= run}[b = false] ≤ (N : ℝ≥0∞) / blsOrder + ε_G2 := by
    refine (prEvent_bind_le_prEvent_add_of_support sample run (fun r => ∃ j, pub.separateCore w r j = 0)
      (fun b => b = false) (ε := ε_G2) ?_).trans (add_le_add idBound le_rfl)
    intro r _ good
    have clean : ∀ j, pub.separateCore w r j ≠ 0 := fun j eq => good ⟨j,eq⟩
    simp only [run, ite_eq_left clean]
    exact separateAfterPreparation (pub.holder w r (pub.separateCore w r)) (base := base) (ctx.deviceContext_length _ _ _ _)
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
